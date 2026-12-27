import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36512 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582308) (lf 1117018065000661092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695939) (lf 125358554284132) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 8707908114877520871436) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219425) (lf 3342685) (lf 5436219425) (lf 5436219425)) (node (lf 11879702671) (lf 7084360458003596869660) (lf 11879702671) (lf 11879702671)) (node (lf 1108003719927611542) (lf 76973800554508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192074417) (lf 8707908115977032499214) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 270365) (lf 878297595318222876) (lf 270365) (lf 270365)) (node (lf 1466519) (lf 8264979106917989695528) (lf 1466519) (lf 1466519)) (node (lf 123710025195679) (lf 1062947929356861476) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615707) (lf 9445624766435030515744) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677893785) (lf 109964250480692) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 1080989266572247086) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 8559928838321111941132) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680482238421270592) (lf 9445723854422925869104) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 6420178589958019465240) (lf 12416589993) (lf 12416589993)) (node (lf 6241755149) (lf 139654084493438) (lf 6241755149) (lf 6241755149)) (node (lf 13429720636300764741676) (lf 6051252710184853962766) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080579607) (lf 3228009) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 131954818383900) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255135771) (lf 806234502782550030) (lf 8255135771) (lf 8255135771)) (node (lf 2007219) (lf 6493992588950267789338) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 8412724196293774934056) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 1071953475719815216) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615725) (lf 8707908125872637149216) (lf 8389615725) (lf 8389615725))) (node (node (lf 15235063971) (lf 131954483085370) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 1008916279774150708) (lf 8657575969) (lf 8657575969)) (node (lf 128108608643271) (lf 6493974566855176880140) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224686305) (lf 8191345269503022563398) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 106507) (lf 3195205) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 1080989265095852056) (lf 3288703013) (lf 3288703013)) (node (lf 7449731087) (lf 1080989269256601686) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368016167084) (lf 8707601871202370748430) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416458905) (lf 3424627) (lf 12416458905) (lf 12416458905)) (node (lf 132503030833321) (lf 1135039057962696732) (lf 132503030833321) (lf 132503030833321)) (node (lf 105181121531399715726917660) (lf 806241100657721370) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566565) (lf 1044919782925271066) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326799) (lf 963877533915988008) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559533) (lf 1080962878158569516) (lf 4362559533) (lf 4362559533)) (node (lf 6510223393) (lf 135804584968272) (lf 6510223393) (lf 6510223393)) (node (lf 1153060609606910172) (lf 999889283538616356) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99517145063587) (lf 123158725681248) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 8781388846397831544844) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 1153043558988234832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81605370723245044522893318) (lf 3178833) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 8412471988117571960860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 9372081021903331885156) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 9445624756539425865742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 837756402579759250) (lf 3211649) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344028) (lf 1044933530578911264) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2040055) (lf 8707601881097975398432) (lf 2040055) (lf 2040055))) (node (node (lf 2214846489) (lf 131954482970668) (lf 2214846489) (lf 2214846489)) (node (lf 8389042221) (lf 1135023665873649708) (lf 8389042221) (lf 8389042221)) (node (lf 15504007331) (lf 1153057309057876060) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 8781713118765142343716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6912532515) (lf 1008923970718318603) (lf 6912532515) (lf 6912532515)) (node (lf 8486466154191170060422) (lf 131955623985216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 9445624755439914237964) (lf 132506789388457) (lf 132506789388457)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 10920940896786848227364) (lf 1117019164512288870) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925315) (lf 138552693817468) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 9445795892225754628108) (lf 16040943843) (lf 16040943843))) (node (node (lf 221203) (lf 3277151) (lf 221203) (lf 221203)) (node (lf 105015240155279) (lf 9371756723147742019612) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272537) (lf 1112511163147206668) (lf 6510272537) (lf 6510272537)) (node (lf 141303419347121) (lf 9445795893325266255886) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 237581) (lf 109964250284060) (lf 237581) (lf 237581)) (node (lf 1368215) (lf 8412580081105698816040) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 1153019921904435236) (lf 140202699612375) (lf 140202699612375)) (node (lf 8255266875) (lf 1062937480238071840) (lf 8255266875) (lf 8255266875))) (node (node (lf 864779649745649816) (lf 1026927929504596020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 7084387492795500675124) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 5903651734897633214476) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304359002353) (lf 9445732861622180626480) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 6641602569237720039448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480269) (lf 1026943874570682464) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873125) (lf 8117288046444081840142) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10268893319) (lf 3244397) (lf 10268893319) (lf 10268893319)) (node (lf 4362477615) (lf 1026937273742819356) (lf 4362477615) (lf 4362477615)) (node (lf 14832853147) (lf 78070694699022) (lf 14832853147) (lf 14832853147)) (node (lf 2023603) (lf 8560027925209495666714) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 1117024660258488360) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 1153057306105086000) (lf 8657838175) (lf 8657838175)) (node (lf 8658067549) (lf 7305703376888051138596) (lf 8658067549) (lf 8658067549))) (node (node (lf 55528088969251) (lf 109964250579008) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744817) (lf 1026937275353432116) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 8191075021639542636556) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250817) (lf 8707863110767084290118) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 3020136461) (lf 3342661) (lf 3020136461) (lf 3020136461)) (node (lf 7315267629) (lf 954849992890368028) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 1080990369439334496) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007367613317292) (lf 792711605111881742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50029859676187) (lf 3375481) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080961229026328744) (lf 9297942726354516951070) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890977949) (lf 806234503990509600) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114389) (lf 8191345245313766752282) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 131954482937896) (lf 122606218076303) (lf 122606218076303)) (node (lf 3959857181) (lf 8412580083304722071596) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 135805524607056) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023726687) (lf 1153011673150914596) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436579) (lf 136352865214584) (lf 125906229436579) (lf 125906229436579)) (node (lf 2654284) (lf 1008922877246570554) (lf 2654284) (lf 2654284)) (node (lf 132506789404901) (lf 8117360102938608271372) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244301) (lf 1071986461069115472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 113261375774854) (lf 3293521) (lf 113261375774854) (lf 113261375774854)) (node (lf 1062946280693858444) (lf 6862963500321660567580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14765695186) (lf 1144052859924365436) (lf 14765695186) (lf 14765695186)) (node (lf 140203773485231) (lf 1062927584633421838) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 981886983952621714) (lf 878288798956634136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098979476296319140) (lf 6641602578033813061672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 1071944679626792992) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 792721500716531744) (lf 2039929) (lf 2039929))) (node (node (lf 4362346525) (lf 878307492130979886) (lf 4362346525) (lf 4362346525)) (node (lf 11658900736126495391772) (lf 9150611975841031946284) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 6778806309) (lf 1071986461069115443) (lf 6778806309) (lf 6778806309)) (node (lf 2105473) (lf 8707755012281399296048) (lf 2105473) (lf 2105473))) (node (node (lf 11745419427) (lf 131955758227542) (lf 11745419427) (lf 11745419427)) (node (lf 647245) (lf 9150593972437638709312) (lf 647245) (lf 647245)) (node (lf 136905372803273) (lf 1062926485121794060) (lf 136905372803273) (lf 136905372803273)) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 138554572824700) (lf 11879653543) (lf 11879653543)) (node (lf 663629) (lf 1026943873765376096) (lf 663629) (lf 663629)) (node (lf 2056427) (lf 6493947546356924235790) (lf 2056427) (lf 2056427))) (node (node (lf 3557007385) (lf 3391845) (lf 3557007385) (lf 3557007385)) (node (lf 16040452263) (lf 1080966175619760156) (lf 16040452263) (lf 16040452263)) (node (lf 189122443132952) (lf 1112518859728715788) (lf 189122443132952) (lf 189122443132952)) (node (lf 1153054011731837104) (lf 7305631313796454940698) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521223397517) (lf 1026927927893983260) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515577) (lf 116561655693352) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194702) (lf 135801497845808) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 8560280130087163756576) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008911880453079192) (lf 1135014320561684532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 1080966177230372916) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 693631313797922828) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 8781713125362212110384) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13490135175) (lf 3326269) (lf 13490135175) (lf 13490135175)) (node (lf 12550774947) (lf 9150449835259330035736) (lf 12550774947) (lf 12550774947)) (node (lf 6376005711) (lf 131956697890916) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 8781370833098833657870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 3162479) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 1144030864054665244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 990890333842407438) (lf 14698569883) (lf 14698569883)) (node (lf 1859795) (lf 8117360110635189665818) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550765582) (lf 1144021518340046878) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622825) (lf 9372080988917983051816) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 1112510067527876678) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180253) (lf 8560081973902582349860) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 8265105214304626065460) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 9445453618654073847820) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171700928) (lf 999920069864292432) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13691617421) (lf 3260743) (lf 13691617421) (lf 13691617421)) (node (lf 59926403915789) (lf 1080950782456741916) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223439) (lf 9298276029010826690656) (lf 6510223439) (lf 6510223439)) (node (lf 13503584176538450182222) (lf 8707655914397899292686) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85232590957988797898440714) (lf 3539321) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 434227) (lf 954865386187603998) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 891811143248035872) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 9445732849527552720922) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 878300894926897196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389091357) (lf 1035937877001551916) (lf 8389091357) (lf 8389091357)) (node (lf 123709958095008) (lf 140749501890640) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985951) (lf 8781641061171104284708) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229502117) (lf 123159530176523) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1135023666813173818) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 8781442889593360089100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162383) (lf 8707863122861712195676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 3288457229) (lf 3227993) (lf 3288457229) (lf 3288457229)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 1112477078286237708) (lf 1761367) (lf 1761367)) (node (lf 8855513644349823500462) (lf 8560280120191559106574) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129505521691) (lf 116561320017944) (lf 51129505521691) (lf 51129505521691)) (node (lf 93696104730989123072213014) (lf 6862999535715749363752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701903) (lf 806241101328810020) (lf 69825498701903) (lf 69825498701903)) (node (lf 141303956185273) (lf 8707655924293503942688) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6510092321) (lf 1008913530592428078) (lf 6510092321) (lf 6510092321)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 5682236762817187397644) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808609) (lf 1044931877553176624) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503515783) (lf 1035951072684589152) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 9298185939426093072448) (lf 876623) (lf 876623)) (node (lf 9150666052579048063144) (lf 8560280119092047478796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326235)))) (node (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289445) (lf 1144052856904466556) (lf 128104984289445) (lf 128104984289445)) (node (lf 761933) (lf 131956832010342) (lf 761933) (lf 761933)) (node (lf 68726792478765) (lf 8559982882616152113166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 151736094490642) (lf 3424615) (lf 151736094490642) (lf 151736094490642)) (node (lf 131403384938639) (lf 8486367050803601473564) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1153019920293822476) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 8560009910810986151962) (lf 2023669) (lf 2023669))) (node (node (lf 87971467575436) (lf 1135014318951071772) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543129) (lf 1008922876038610984) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 1044933531652653104) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8560289137286418513952) (lf 16846119099) (lf 16846119099))) (node (node (lf 6644080675) (lf 116561320296506) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 8412580087702768582708) (lf 17114325151) (lf 17114325151)) (node (lf 61029808365639) (lf 8707556834106585333772) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358772929) (lf 999907975236288582) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13423018118) (lf 3473729) (lf 13423018118) (lf 13423018118)) (node (lf 128655344124076) (lf 1026937273474383896) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731143) (lf 138554572963964) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590605) (lf 738668409583337486) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 1080987066340999196) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718605853) (lf 1071934784022142990) (lf 68725718605853) (lf 68725718605853)) (node (lf 2007157) (lf 891797393983979546) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 878304193193394216) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 7084360466799689891884) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 120958292295760) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 8117459195324550135844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773348927599102173218) (lf 1135014321366990912) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1153027620231119008) (lf 1080989266974900276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 8117306059743079727116) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 1153042459476590672) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2080497671) (lf 3244363) (lf 2080497671) (lf 2080497671)) (node (lf 15906250925) (lf 6641584557038233780252) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 1117024664285020260) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 8117459183229922230286) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 131955623706654) (lf 1482931) (lf 1482931)) (node (lf 121510330736797) (lf 87968916832288) (lf 121510330736797) (lf 121510330736797)) (node (lf 9298276040562678857908) (lf 738678305187987488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 116561320181804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362444829) (lf 1008922876307046444) (lf 4362444829) (lf 4362444829)) (node (lf 6913040483) (lf 1062970470351863900) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 8781650068370359042084) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1026919682631049378) (lf 16107864259) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468229558850871302) (lf 1080989267377553466) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136904835915945) (lf 8191246158425383026700) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440913) (lf 9445777921807710224476) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5436219407) (lf 3195229) (lf 5436219407) (lf 5436219407)) (node (lf 91277957943850287122137102) (lf 8412499009715336232988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631495) (lf 891811141905858572) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107241) (lf 8560289127390813863950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946378253) (lf 1144021517937393688) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 9150395800859894513704) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 135800692539428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8117459193125526880288) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123705863954589) (lf 1135014320159031342) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 1026937274950778926) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 7305550241306580729868) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 8191345257408394657840) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695949) (lf 1135039060378615872) (lf 1695949) (lf 1695949)) (node (lf 7315742819) (lf 8560289126291302236172) (lf 7315742819) (lf 7315742819)) (lf 3211553))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 10920940892388331929636) (lf 1135032463510175844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794255) (lf 126458065911910) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 8781695091172493295628) (lf 15906726115) (lf 15906726115))) (node (node (lf 1225005489071439884) (lf 3162463) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 16040468655) (lf 900818891990007836) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 135799081926668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419363505) (lf 8781695092272004923406) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6241394717) (lf 878300893853155356) (lf 6241394717) (lf 6241394717)) (node (lf 1564839) (lf 9150422822457658785832) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 1112518861339328548) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615675) (lf 990879885126402080) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863938201) (lf 116561320247348) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 9298185929530488422446) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 8707502790911056789516) (lf 134705812644005) (lf 134705812644005)) (node (lf 14167680482238152835136) (lf 8560289146082511536176) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 9297870665461944008728) (lf 128105521225897) (lf 128105521225897)) (node (lf 7315496973) (lf 1008923978503028822) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845393964) (lf 6493974567954688507918) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5838725143) (lf 3309929) (lf 5838725143) (lf 5838725143)) (node (lf 3288719405) (lf 1135017067730141212) (lf 3288719405) (lf 3288719405)) (node (lf 14967087323) (lf 806241099852414990) (lf 14967087323) (lf 14967087323)) (node (lf 2056439) (lf 738675006653104154) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 109964250300446) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 9298167911833444024360) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 1071955129416925232) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889558125) (lf 8781695102167609573408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1368227) (lf 1116999922454822970) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 1026930678283665460) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 7305631306099873546252) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224686273) (lf 8707854103567829532742) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 122891) (lf 3227973) (lf 122891) (lf 122891)) (node (lf 26941055082509) (lf 1080990364607496216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9298185951520720978006) (lf 14966972615) (lf 14966972615)) (node (lf 8855504637150434525356) (lf 8781388847497343172622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101165808427158) (lf 3473779) (lf 101165808427158) (lf 101165808427158)) (node (lf 132504104607917) (lf 1144046257217454108) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492372788972978204) (lf 98416626106394) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389566517) (lf 1062934181703188506) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 1008913530189774888) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362559517) (lf 9297969755648862617644) (lf 4362559517) (lf 4362559517)) (node (lf 8657838113) (lf 127555362160720) (lf 8657838113) (lf 8657838113)) (node (lf 1139548161054703836) (lf 1044925280483409956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905424130211) (lf 125357748936804) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 1080969476167958586) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311524) (lf 9445471633052583362572) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3383707) (lf 1062977062656868432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 96217938911367) (lf 3211601) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577765) (lf 1080956280014962716) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1117024664419237990) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735759) (lf 990869989521752078) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981871590655615122) (lf 3309953) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434213) (lf 9298185920734395400222) (lf 434213) (lf 434213)) (node (lf 9298167940976811278492) (lf 1112516662047604768) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089207) (lf 8781388857392947822624) (lf 2089207) (lf 2089207))) (node (node (lf 4362346527) (lf 1116999921515298860) (lf 4362346527) (lf 4362346527)) (node (lf 8389042205) (lf 8412724198492798189612) (lf 8389042205) (lf 8389042205)) (node (lf 8634112179769926238370) (lf 1112518865231642718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099733975230) (lf 891809488611885104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6912598055) (lf 1008923977362178134) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 1135023667215827008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 990868890010124300) (lf 136904835899593) (lf 136904835899593)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 1135033563021803622) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925339) (lf 1008923977697722454) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 9445804899425009385484) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3293535) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 7084387479601361141788) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 1044933529236733964) (lf 8120885273) (lf 8120885273)) (node (lf 141303419314353) (lf 9445804900524521013262) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6241361933) (lf 116561320050716) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 8486367057400671240232) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 891811144321777712) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 1071944679627030560) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008894837821505688) (lf 1035935128759353396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 900822192135553076) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867797004452) (lf 6051225687487578062860) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002337) (lf 8707908134668730171440) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (node (lf 11745468579) (lf 954857689203441688) (lf 11745468579) (lf 11745468579)) (node (lf 129757137707148) (lf 131956429455456) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091627) (lf 8191075022739054264334) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429659287) (lf 3260781) (lf 14429659287) (lf 14429659287)) (node (lf 3288703017) (lf 131955623690268) (lf 3288703017) (lf 3288703017)) (node (lf 14967070931) (lf 98415820800014) (lf 14967070931) (lf 14967070931)) (node (lf 2056419) (lf 9445471640749164757018) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 1035935127282958366) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 1135039058768003112) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 108863664291910) (lf 6510338081) (lf 6510338081)) (node (lf 8389501021) (lf 792723699739787300) (lf 8389501021) (lf 8389501021))) (node (node (lf 55528894275619) (lf 116561320345664) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744801) (lf 131955623886900) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008828350631) (lf 8560009903114404757516) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303956119745) (lf 8781650087062056714310) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9887797121271134789642) (lf 3162439) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 59926672416781) (lf 7895918118056491204636) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972559) (lf 1117024664016584800) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 8117360104038119899150) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 3424633) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080969475564880044) (lf 7084360459103108497438) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766869) (lf 1112479278651703328) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114357) (lf 8707854079378573721626) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 1116999921246863400) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389091381) (lf 1080969475228434476) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490593) (lf 130849266335795) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 8191345250811324891172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 138551888470140) (lf 99517413531813) (lf 99517413531813)) (node (lf 21744091212) (lf 1026937275756085306) (lf 21744091212) (lf 21744091212)) (node (lf 136904835916005) (lf 8191147079233580695564) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260685) (lf 1153051255569743952) (lf 3260685) (lf 3260685)))) (node (node (node (lf 113261375897743) (lf 3162451) (lf 113261375897743) (lf 113261375897743)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 16376307922) (lf 806222408020246540) (lf 16376307922) (lf 16376307922)) (node (lf 140203773452463) (lf 1071934784022380558) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 878296495538143256) (lf 1286173) (lf 1286173)) (node (lf 134152566751396) (lf 6862963506918730334248) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701915) (lf 1071955128343183392) (lf 69825498701915) (lf 69825498701915)) (node (lf 8658034793) (lf 8117360113933724549152) (lf 8658034793) (lf 8658034793))) (node (node (lf 6509830173) (lf 109964250431534) (lf 6509830173) (lf 6509830173)) (node (lf 11658900736126495326236) (lf 9298185928430976794668) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 7315726437) (lf 1071986465699643500) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841401) (lf 9445624775231123537968) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515811) (lf 1117010368419266646) (lf 15503515811) (lf 15503515811)) (node (lf 745549) (lf 9298167925027583557696) (lf 745549) (lf 745549)) (node (lf 136905372803241) (lf 1071933684510752780) (lf 136905372803241) (lf 136905372803241)) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3359023) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 139654084452478) (lf 15637749927) (lf 15637749927)) (node (lf 6241787981) (lf 1035953272043389028) (lf 6241787981) (lf 6241787981)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613))) (node (node (lf 1243022086335823890) (lf 3457381) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 12819226767) (lf 9297996768450533867548) (lf 12819226767) (lf 12819226767)) (node (lf 189124053827608) (lf 1071933684510515212) (lf 189124053827608) (lf 189124053827608)) (node (lf 1153054011731804336) (lf 720660608143589402) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 121506840682651) (lf 1035935127148740636) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639465) (lf 1026930677478359080) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 990890336124108848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 8707854082677108604960) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880453062808) (lf 1144021519816441908) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616163) (lf 8117261023746805940236) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304358969537) (lf 9445795912016963928112) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13490266247) (lf 3350935) (lf 13490266247) (lf 13490266247)) (node (lf 15772000419) (lf 9298023787849274884120) (lf 15772000419) (lf 15772000419)) (node (lf 7449747535) (lf 1135032464651026532) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 9445453619753585475598) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 8265105201110486532124) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 1044933529370951694) (lf 16846119067) (lf 16846119067)) (node (lf 1859763) (lf 8191147086930162090010) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 878296496611885096) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 900815594528817196) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 1062958375723958342) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719085) (lf 8707655926492527198244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894341157) (lf 1035935129564659776) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 1080981570393391156) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 6493992581253686394892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171569856) (lf 1044956066809086032) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 112161730035853) (lf 3293511) (lf 112161730035853) (lf 112161730035853)) (node (lf 7315234829) (lf 9150296715071022415900) (lf 7315234829) (lf 7315234829)) (node (lf 1513262256791076940) (lf 9372063005305799114848) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13503516619794991923246) (lf 8781442890692871716878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483379) (lf 9298023791147809767454) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 1112497970349654048) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 9445777885523826507802) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 878304193461829676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362510381) (lf 131954818514988) (lf 4362510381) (lf 4362510381)) (node (lf 1153045214564941984) (lf 140754065293392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 9445723847825856102436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 810742502202319010) (lf 123159530987616) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 56630687948871) (lf 1144030866067931194) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 9445525676248111906828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211535) (lf 8781650099156684619868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5435940877) (lf 3277145) (lf 5435940877) (lf 5435940877)) (node (lf 11142112670088899641358) (lf 9150359765465805717532) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376054867) (lf 806234502648332300) (lf 6376054867) (lf 6376054867)) (node (lf 9372026984762365821102) (lf 8707854072781503954958) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946378253) (lf 1008913529116033048) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 7084360464600666636328) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 792723702357032996) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284712) (lf 8781442900588476366880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87046201075363972919820312) (lf 1035935128356700206) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592315) (lf 954862088726413358) (lf 4362592315) (lf 4362592315)) (node (lf 7315693605) (lf 5903597691702104670220) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808577) (lf 1062946276331094064) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8486285992611741450374) (lf 131956429316192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 1080990367291850816) (lf 647179) (lf 647179)) (node (lf 9150666052578913616040) (lf 8707854071681992327180) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473695)))) (node (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 12416524453) (lf 6641530511643681980440) (lf 12416524453) (lf 12416524453)) (node (lf 893005) (lf 1117019164847833190) (lf 893005) (lf 893005)) (node (lf 68726792429613) (lf 8707556835206096961550) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 151736094523410) (lf 3457383) (lf 151736094523410) (lf 151736094523410)) (node (lf 131404458745999) (lf 1080969474154692636) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087635) (lf 1153057303689166860) (lf 6376087635) (lf 6376087635)) (node (lf 2056437) (lf 8707583863400931000346) (lf 2056437) (lf 2056437))) (node (node (lf 120957017759898) (lf 1144021518205829148) (lf 120957017759898) (lf 120957017759898)) (node (lf 8120705081) (lf 1026937274548125736) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 1112516663121346608) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8707863089876363362336) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10699552943005363372067) (lf 1008913531397734458) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 1080969475765305396) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 8781343810401557757964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751857) (lf 1062958370958999622) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13423149190) (lf 3522881) (lf 13423149190) (lf 13423149190)) (node (lf 128655344107682) (lf 1117009266021957656) (lf 128655344107682) (lf 128655344107682)) (node (lf 5302181903) (lf 1135043459767304312) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 8117306060842591354894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 204823) (lf 3482023) (lf 204823) (lf 204823)) (node (lf 132503030849705) (lf 9371954881531346681884) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492374438441861196) (lf 1071955127135223822) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8389599349) (lf 8191246166121964421146) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 954862088592195628) (lf 16845856923) (lf 16845856923)) (node (lf 53332555735073) (lf 120954265763920) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 8560181053094384680996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348927599370608674) (lf 1144021520621748288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231053472) (lf 9298185932829023305780) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500755045) (lf 8191093036038052151308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 1044957166320730192) (lf 3162371) (lf 3162371)))) (node (node (node (lf 3154370575) (lf 3260747) (lf 3154370575) (lf 3154370575)) (node (lf 11611185293) (lf 6862945485923151052828) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 1135039062794535012) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 8191246159524894654478) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 1135023664934125598) (lf 1532083) (lf 1532083)) (node (lf 139103053717661) (lf 135800424103968) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 8117306070738196004896) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1008913530458210348) (lf 1318945) (lf 1318945)) (node (lf 8389140525) (lf 1026937274816561196) (lf 8389140525) (lf 8389140525)) (node (lf 7181492323) (lf 1071977664975962163) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824383) (lf 8707908128071660404772) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026919682631073957) (lf 136353670520952) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 1135039059975962682) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 8560181039900245147660) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457297) (lf 9445795936206219739228) (lf 3457297) (lf 3457297)))) (node (node (node (lf 3288604685) (lf 3244381) (lf 3288604685) (lf 3288604685)) (node (lf 11142328850567594819598) (lf 1080959578549895196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122609976533143) (lf 1112497969007476748) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363565) (lf 8707863079980758712334) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 9297969753449839362088) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 990890335318802468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315186360) (lf 8191246169420499304480) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106113677910169) (lf 1144021519413788718) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 131955623837742) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 639588118269378572) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 8560280138883256778800) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 31339370061861) (lf 1035953271707844708) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679555) (lf 1144046259633373248) (lf 1679555) (lf 1679555)) (node (lf 8255283307) (lf 8707863078881247084556) (lf 8255283307) (lf 8255283307)) (lf 3244321))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 10920940896786378440740) (lf 1144039662764933220) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925327) (lf 16107864264) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 9445777877827245113356) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023082331373580) (lf 3211615) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 97318524477583) (lf 954862087518453788) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 1112510063635562508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347177) (lf 9445777878926756741134) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214830093) (lf 878304192388087836) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 9297996775047603634216) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 1071946878650048548) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833435) (lf 999887084515360800) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454621) (lf 963877534721294388) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 1080990366083891246) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 8781289767206029213708) (lf 134706081079461) (lf 134706081079461)) (node (lf 14167680481138641207360) (lf 8707863098672456384560) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 15637815465) (lf 6641584554839210524696) (lf 15637815465) (lf 15637815465)) (node (lf 15906611405) (lf 1026938377012543574) (lf 15906611405) (lf 15906611405)) (node (lf 110016824868412175078228012) (lf 7305631307199385174030) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 963886878959517724) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853203) (lf 1112485874513608718) (lf 14832853203) (lf 14832853203)) (node (lf 2023651) (lf 8117306067439661121562) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165851) (lf 116561320067102) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 1080989266169593896) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 1112519961656279088) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 8781713116566119088160) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1859747) (lf 1135014320964337722) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268019740704) (lf 1135017069340753972) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777063) (lf 720652911562194956) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 8781641079862801956934) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 221195) (lf 3260741) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 1144046256949018648) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 1080989269927690336) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368015970476) (lf 9445471634152094990350) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 9372062967922403770396) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441746460) (lf 1112518860668239898) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16980582645) (lf 1071941381092147226) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140539) (lf 7084387488397454164012) (lf 8389140539) (lf 8389140539)) (node (lf 70925010214945) (lf 135805256138832) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609204256988) (lf 1062939679261327396) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 99517413499043) (lf 126457260564582) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 1621353597059760168) (lf 7305703363693911605260) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178765) (lf 1071984262045827152) (lf 3178765) (lf 3178765)))) (node (node (node (lf 95668115988614) (lf 3244369) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577741) (lf 9297915703657241051164) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1135043461646352504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 999877188910710798) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981886983952629915) (lf 107214463729675) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167217918116) (lf 1080990365010149406) (lf 101167217918116) (lf 101167217918116)) (node (lf 9298154428528259072156) (lf 1062947929088426016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023655) (lf 9445471644047699640352) (lf 2023655) (lf 2023655))) (node (node (lf 6509830175) (lf 1135014320024813612) (lf 6509830175) (lf 6509830175)) (node (lf 8388976669) (lf 8486529189186280128556) (lf 8388976669) (lf 8388976669)) (node (lf 1876069) (lf 1071978769118249054) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 8117459201921619902512) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745435815) (lf 1026938375871692886) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 9298122889031309770816) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 999876089399083020) (lf 136904835899561) (lf 136904835899561)) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1144040762276560998) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398220994) (lf 1035945575461994582) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1958123) (lf 5903651735997144842254) (lf 1958123) (lf 1958123))) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 900822190524940316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967193) (lf 1112516660705427468) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011731837160) (lf 6051252716781923729434) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 761885) (lf 963877533110681628) (lf 761885) (lf 761885)) (node (lf 2023575) (lf 9150449844055423057960) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 1112497971423395888) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 1153009474127659040) (lf 16980599019) (lf 16980599019))) (node (node (lf 8265006124671624773784) (lf 131954483036212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 954865387663999028) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 6493947545257412608012) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002305) (lf 8781695110963702595632) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 12550791341) (lf 1080958478769815576) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 1117015867118256224) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 8560009904213916385294) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 4362477613) (lf 1117009266290393116) (lf 4362477613) (lf 4362477613)) (node (lf 16846151899) (lf 78073312182286) (lf 16846151899) (lf 16846151899)) (node (lf 2056403) (lf 7305703371390492999706) (lf 2056403) (lf 2056403))) (node (node (lf 52231030431771) (lf 131954482855966) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711688377) (lf 1144046258022760488) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 135802974240838) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 8117360116132747804708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29140078370853) (lf 963877535526600768) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 1135023666410520628) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 8707583855704349605900) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303419248833) (lf 8781713137456840015942) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11544002701) (lf 3211591) (lf 11544002701) (lf 11544002701)) (node (lf 3020201997) (lf 8264852999531353325596) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 1135039062526099552) (lf 16040714383) (lf 16040714383)) (node (lf 69826438324327) (lf 8191147080333092323342) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85232590831888008332066826) (lf 3449251) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1080969475564880040) (lf 1080962877219045406) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510733455517) (lf 806241101060374560) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549861) (lf 8707863086577828479002) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 1135014319756378152) (lf 122608365592719) (lf 122608365592719)) (node (lf 3959791645) (lf 9298023798844391161900) (lf 3959791645) (lf 3959791645)) (node (lf 141302345474209) (lf 130853897093200) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 8560280132286187012132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 139651400097918) (lf 125905692598437) (lf 125905692598437)) (node (lf 2654308) (lf 131955623936058) (lf 2654308) (lf 2654308)) (node (lf 128108608659657) (lf 8560081960708442816524) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293453) (lf 1153052355081388112) (lf 3293453) (lf 3293453)))) (node (node (node (lf 927837191354310790) (lf 3195219) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026184060967) (lf 954857689471877148) (lf 61026184060967) (lf 61026184060967)) (node (lf 134155184283858) (lf 1112467182681440268) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762366017742) (lf 1152999578523009038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214830107) (lf 878297595049787416) (lf 2214830107) (lf 2214830107)) (node (lf 466983) (lf 7084324435803647606824) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 1112519960582537248) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643749955258445950943288) (lf 8191147090228696973344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4362346521) (lf 116561320198190) (lf 4362346521) (lf 4362346521)) (node (lf 11658900732827557789724) (lf 1135039059036438572) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 59930430971941) (lf 1112519965682810988) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841377) (lf 990888681219424304) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11745419399) (lf 1135024766928781398) (lf 11745419399) (lf 11745419399)) (node (lf 876621) (lf 9371954901322555981888) (lf 876621) (lf 876621)) (node (lf 132506789159081) (lf 1152998479011381260) (lf 132506789159081) (lf 132506789159081)) (lf 3244315)))) (node (node (node (node (lf 106663500726406) (lf 3440943) (lf 106663500726406) (lf 106663500726406)) (node (lf 101716705222821) (lf 1135043458626453624) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315529805) (lf 131956697792612) (lf 7315529805) (lf 7315529805)) (node (lf 68726792478821) (lf 693632413309550606) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 151734483877906) (lf 3359079) (lf 151734483877906) (lf 151734483877906)) (node (lf 16040583343) (lf 954868684588318748) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1071955127001006092) (lf 1794139) (lf 1794139)) (node (lf 1153054011597586608) (lf 8117288053041151606810) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 121506572230797) (lf 131954482839580) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639541) (lf 131954818482216) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 999897535378866224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 8781641058972081029152) (lf 17114816731) (lf 17114816731))) (node (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 954868686198931508) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 8191048000041778364428) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358904033) (lf 9445804919216218685488) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13490266265) (lf 3375425) (lf 13490266265) (lf 13490266265)) (node (lf 102266259734690) (lf 963886878691082264) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465167) (lf 1135033564162654310) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091565) (lf 6493992582353198022670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3244399) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 1080981568782778396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 1112516660839645198) (lf 1810525) (lf 1810525)) (node (lf 1728691) (lf 8707655920994969059354) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 878297596123529256) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 954858790057263148) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 1112518863621029958) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719069) (lf 8781442902787499622436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773132750418941878306) (lf 131954483134528) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 869299194036617376) (lf 9298167918430513791028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266164902) (lf 7305649320498383061004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506746634698944) (lf 1062970465587003472) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 112161730035853) (lf 3162443) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686309) (lf 9371657643955939688476) (lf 11879686309) (lf 11879686309)) (node (lf 6107619411) (lf 9372081019704308629600) (lf 6107619411) (lf 6107619411)) (node (lf 13503584176538449985582) (lf 9445525677347623534606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 417827) (lf 131954818400286) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 87966299349024) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 6493992592248802672672) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 878307491996762156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362510365) (lf 1117002670294368300) (lf 4362510365) (lf 4362510365)) (node (lf 140752589668512) (lf 1112511168515915868) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887615) (lf 8560289139485441769508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026915284316102818) (lf 125358554243172) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1468229559387799623) (lf 1080987068354265146) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 132506789404841) (lf 891789697402585100) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260687) (lf 9445732885811436437596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 3288604687) (lf 3342681) (lf 3288604687) (lf 3288604687)) (node (lf 11142328850567662002214) (lf 9297933718055750565916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839151175) (lf 806241099718197260) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762097385646) (lf 8781641049076476379150) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 237595) (lf 131954482806808) (lf 237595) (lf 237595)) (node (lf 1564857) (lf 8264952085320225423400) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 1112485875990003748) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 9445525687243228184608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357631641) (lf 131954482987054) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 1026930677881012270) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 6051171644292049518604) (lf 7852564517) (lf 7852564517)) (node (lf 70927023611969) (lf 1071953475720052784) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 9298194946625347829824) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 8781641047976964751372) (lf 1925227) (lf 1925227)) (lf 3490079)))) (node (node (node (node (lf 1171591) (lf 3211569) (lf 1171591) (lf 1171591)) (node (lf 128105521160357) (lf 954848893110288408) (lf 128105521160357) (lf 128105521160357)) (node (lf 630797) (lf 136355549610104) (lf 630797) (lf 630797)) (node (lf 13429788191944845590604) (lf 8781343811501069385742) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 151736094523416) (lf 3539303) (lf 151736094523416) (lf 151736094523416)) (node (lf 8781505959783715618958) (lf 9298023790048298139676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8255168603) (lf 806232303759261710) (lf 8255168603) (lf 8255168603)) (node (lf 2007267) (lf 8781370839695903424538) (lf 2007267) (lf 2007267))) (node (node (lf 120956816408716) (lf 878294296917508126) (lf 120956816408716) (lf 120956816408716)) (node (lf 8120639529) (lf 1117009267095699496) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1062947930162167856) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8781650066171335786528) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 1026927929907249210) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 9298023803242437673012) (lf 4362477601) (lf 4362477601)) (node (lf 108203214782563297027211302) (lf 9445426597056309575692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224751841) (lf 1071965570347958342) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 109962438312070) (lf 3547567) (lf 109962438312070) (lf 109962438312070)) (node (lf 128655344124066) (lf 1135023664531472408) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 1144050659022061688) (lf 7449862223) (lf 7449862223)) (node (lf 130307497500845) (lf 8191093037137563779086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 270361) (lf 3359091) (lf 270361) (lf 270361)) (node (lf 132504104607919) (lf 1080990364875931676) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839366271999406604316) (lf 1112519959374577678) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8121131109) (lf 990876586591518746) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 109964250382376) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126004372998078618) (lf 8264952087519248678956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 135804450734160) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609606975724) (lf 8707755005684329529380) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10773348927599370633253) (lf 14228717763) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 9445602264933327044768) (lf 1135039059573309492) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498665) (lf 8560027917512914272268) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227907) (lf 1062971565098647632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5301854223) (lf 3293515) (lf 5301854223) (lf 5301854223)) (node (lf 15906218149) (lf 7084306414808068325404) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 1144046262049292388) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 8707754993589701623822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 8412679154799943008286) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 1112510064977739808) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 8191093047033168429088) (lf 1040503) (lf 1040503))) (node (node (lf 18144022470681) (lf 1026927928967725100) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389140509) (lf 131955623821356) (lf 8389140509) (lf 8389140509)) (node (lf 15504023779) (lf 1071977669606621276) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 8781695104366632828964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3154452519) (lf 138552693776508) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 1026930679088971840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 8707754992490189996044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 9445804943405474496604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5436088333) (lf 3277149) (lf 5436088333) (lf 5436088333)) (node (lf 11879702695) (lf 9150368772665060474908) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 76971183071244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107185) (lf 8781650056275731136526) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6241361947) (lf 878294296783290396) (lf 6241361947) (lf 6241361947)) (node (lf 1564851) (lf 7084387486198430908456) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424395685918) (lf 1044933530847346724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 8707755003485306273824) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954585) (lf 878304193998700596) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 1135023666007867438) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 8117206980551277395980) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 8707854091473201627184) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 57727649128485) (lf 131956696973323) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794253) (lf 117661972889686) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 8781650055176219508748) (lf 7449960547) (lf 7449960547)) (lf 3457315))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3375401) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 10920940896786848227366) (lf 131956831969382) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794243) (lf 136353670561912) (lf 1794243) (lf 1794243)) (node (lf 1941739) (lf 8781713105571002810380) (lf 1941739) (lf 1941739))) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967255) (lf 999897532962947084) (lf 8120967255) (lf 8120967255)) (node (lf 132507057856689) (lf 8781713106670514438158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6241394717) (lf 878307490923020316) (lf 6241394717) (lf 6241394717)) (node (lf 2023615) (lf 954868685393625128) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 1071955128611618852) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833403) (lf 1044923081460154400) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454617) (lf 1008913530995081268) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1144046258425413678) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 9445372553860781031436) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002361) (lf 8781650074967428808752) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 15637881001) (lf 6862945483724127797272) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 1117010369560117334) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944442740780) (lf 720654011073822734) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (node (lf 3288719401) (lf 1008922875233304604) (lf 3288719401) (lf 3288719401)) (node (lf 16846135515) (lf 1112497969141694478) (lf 16846135515) (lf 16846135515)) (node (lf 2023635) (lf 8191093043734633545754) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165839) (lf 963877533244899358) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 1080990365681238056) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1153019922709741616) (lf 6510338129) (lf 6510338129)) (node (lf 8658067565) (lf 9445795903220870905888) (lf 8658067565) (lf 8658067565))) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1008922876843917364) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 8117288045344570212364) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956250849) (lf 9445723866517553774662) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 6198817663272125448220) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 9298185957018279116896) (lf 13893165199) (lf 13893165199)) (node (lf 9298226494919463764140) (lf 7305703364793423233038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (node (lf 864788446912544936) (lf 9297915704756752678942) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890978005) (lf 1071955127940530202) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114405) (lf 1153006175592775706) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 1035935127954047016) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959857197) (lf 9297996777246626889772) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 129754385449040) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 1071946878650286116) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 16107765955) (lf 125905692565667) (lf 125905692565667)) (node (lf 21744091212) (lf 1135017069743407162) (lf 21744091212) (lf 21744091212)) (node (lf 1621361843598295080) (lf 792710505600253964) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195149) (lf 1153049056546455632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 113260302033030) (lf 3260753) (lf 113260302033030) (lf 113260302033030)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 1144050660901109880) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507191861423) (lf 1044913185855504398) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134152768102578) (lf 1144046257351671838) (lf 134152768102578) (lf 134152768102578)) (node (lf 9298167940976408625308) (lf 1112518861070893088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023639) (lf 7305703374689027883040) (lf 2023639) (lf 2023639))) (node (node (lf 2214830105) (lf 1144021519279570988) (lf 2214830105) (lf 2214830105)) (node (lf 11658630516849915559964) (lf 1080989266438029356) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 7315693667) (lf 1112519965414375528) (lf 7315693667) (lf 7315693667)) (node (lf 9408965512754617893054) (lf 8191246178216592326704) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503532199) (lf 1035945575126450262) (lf 15503532199) (lf 15503532199)) (node (lf 15570903238) (lf 1080987068756918336) (lf 15570903238) (lf 15570903238)) (node (lf 128108474212521) (lf 1044912086343876620) (lf 128108474212521) (lf 128108474212521)) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 136355549569144) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 131955758268502) (lf 1679437) (lf 1679437)) (node (lf 1925347) (lf 6051225688587089690638) (lf 1925347) (lf 1925347))) (node (node (lf 945853788618670227) (lf 3514795) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11745419407) (lf 954865386053386268) (lf 11745419407) (lf 11745419407)) (node (lf 189124053827670) (lf 1062947927746248716) (lf 189124053827670) (lf 189124053827670)) (node (lf 1085498367919587504) (lf 6493974574551758274586) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6241361933) (lf 1008913529384468508) (lf 6241361933) (lf 6241361933)) (node (lf 9076653869361316282518) (lf 9298023796645367906344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 98418102501424) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 8191345248612301635616) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453079196) (lf 1116999922052169780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 8264979113515059462196) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611172) (lf 7305604284502109274124) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358969585) (lf 9445777897618454413360) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11342651527) (lf 3309885) (lf 11342651527) (lf 11342651527)) (node (lf 15772016813) (lf 7084360455804573614104) (lf 15772016813) (lf 15772016813)) (node (lf 5436465223) (lf 1135030265627770976) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 8707583856803861233678) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 1135023664799907868) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 135799216144398) (lf 14967070875) (lf 14967070875)) (node (lf 2056371) (lf 792718202181648410) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572614550798358) (lf 1116999920575774750) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 990900781685899334) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 8191147092427720228900) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528357437477) (lf 1008913531800387648) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 1144030865665278004) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 8781370831999322030092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171700960) (lf 9445795924111591833670) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13691486349) (lf 3227975) (lf 13691486349) (lf 13691486349)) (node (lf 7315234853) (lf 8412426952121298173980) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 1144046261780856928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438291503) (lf 8560081961807954444302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897477251082) (lf 3473785) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1080969475564863656) (lf 7084387480700872769566) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053766813) (lf 1112485875721568288) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549845) (lf 8781650062872800903194) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 1144021519011135528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389091373) (lf 1026930677746794540) (lf 8389091373) (lf 8389091373)) (node (lf 140752589668572) (lf 135805658841168) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985967) (lf 8707854084876131860516) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125906229469349) (lf 117661972848726) (lf 125906229469349) (lf 125906229469349)) (node (lf 21744091212) (lf 1117009268303659066) (lf 21744091212) (lf 21744091212)) (node (lf 128108608659625) (lf 8707655913298387664908) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326221) (lf 8560289170271767347292) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2214715405) (lf 3211609) (lf 2214715405) (lf 2214715405)) (node (lf 61027123601455) (lf 7895981168451274506268) (lf 61027123601455) (lf 61027123601455)) (node (lf 16376365269) (lf 806232303625043980) (lf 16376365269) (lf 16376365269)) (node (lf 9372026984762366017710) (lf 8191345238716696985614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214830107) (lf 878307490654584856) (lf 2214830107) (lf 2214830107)) (node (lf 516135) (lf 8412490009113151242280) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 792723697793630244) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956283625) (lf 8560081971703559094304) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6509830169) (lf 963877534318641198) (lf 6509830169) (lf 6509830169)) (node (lf 11658900736126092673052) (lf 1144046258291195948) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 7047258149) (lf 1153051258992459884) (lf 7047258149) (lf 7047258149)) (node (lf 70927023841345) (lf 999895880608383024) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503581351) (lf 1026943873429831776) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1080989267780206656) (lf 745551) (lf 745551)) (node (lf 136904835670185) (lf 8191345237617185357836) (lf 136904835670185) (lf 136904835670185)) (lf 3277083)))) (node (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 1144050657881211000) (lf 11879653541) (lf 11879653541)) (node (lf 5436448781) (lf 1135032463845720164) (lf 5436448781) (lf 5436448781)) (node (lf 59930565189677) (lf 8117261024846317568014) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1243022086335823890) (lf 3408231) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 16040452239) (lf 7896071240443822080028) (lf 16040452239) (lf 16040452239)) (node (lf 6376104027) (lf 1112519959240359948) (lf 6376104027) (lf 6376104027)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 963886879764824104) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 1112511165563125808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 9445723845626832846880) (lf 17114816699) (lf 17114816699))) (node (node (lf 2617548835) (lf 109964250529850) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616103) (lf 8559982881516640485388) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304358904001) (lf 990900775847329862) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11275534470) (lf 3440961) (lf 11275534470) (lf 11275534470)) (node (lf 128654538801314) (lf 1008922874964869144) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989319) (lf 136355549708408) (lf 6375989319) (lf 6375989319)) (node (lf 132507057627309) (lf 7305649321597894688782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 9371909845535072895004) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725987057755) (lf 1062947927880466446) (lf 68725987057755) (lf 68725987057755)) (node (lf 9224480056518695862450) (lf 9445525683944693301274) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 878300894658461736) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 6862999537914772619308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321697) (lf 120952453726259) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653533) (lf 891802891542118436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348923201055662114) (lf 1116999922857476160) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1153027620231119024) (lf 9371954894725486215220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 738667310071709708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770504547611443392) (lf 1071977664975962192) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1171471) (lf 3195211) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 6420223628153316507676) (lf 11879686285) (lf 11879686285)) (node (lf 1522266157846519826) (lf 1080990369707769956) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 13503584176538181550126) (lf 891790796914212878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 1026937273877037086) (lf 417811) (lf 417811)) (node (lf 139103053717709) (lf 98417028759584) (lf 139103053717709) (lf 139103053717709)) (node (lf 16443416757) (lf 7305649331493499338784) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 109964250415148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140533) (lf 1144024268058640428) (lf 8389140533) (lf 8389140533)) (node (lf 140752589652128) (lf 1044956071842349148) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358756543) (lf 8707863092075386617892) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1026919682362613922) (lf 126458065870950) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1468220762757849094) (lf 9298167921729048674362) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136904835915977) (lf 8117459182130410602508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375377) (lf 8781695135152958406748) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5436088335) (lf 3178845) (lf 5436088335) (lf 5436088335)) (node (lf 11142328850567662002190) (lf 954858788983521308) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 6376054855) (lf 1112485874379390988) (lf 6376054855) (lf 6376054855)) (node (lf 9372022478413690945710) (lf 9445723835731228196878) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241361947) (lf 1135014318682636312) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 8412526037910170271784) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 98417297195044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 891800692518862880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677910173) (lf 1116999921649516590) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 131954818531374) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 6493893502061884063756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590881) (lf 1153018270220681264) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328519692063703050) (lf 1117024661869101120) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 7449976939) (lf 9445723834631716569100) (lf 7449976939) (lf 7449976939)) (lf 3178785)))) (node (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 1080949682676662296) (lf 15637749925) (lf 15637749925)) (node (lf 7315628109) (lf 138554572865660) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944845590572) (lf 9445426598155821203470) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 116561655595036) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 1112477078420455438) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 9445453626350655242266) (lf 2007251) (lf 2007251))) (node (node (lf 120957017759884) (lf 878297595452440606) (lf 120957017759884) (lf 120957017759884)) (node (lf 8120639513) (lf 1135023665605214248) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 1112518862144634928) (lf 6510338141) (lf 6510338141)) (node (lf 8658067579) (lf 9445732852826087604256) (lf 8658067579) (lf 8658067579))) (node (node (lf 1351843) (lf 1035935129162006586) (lf 1351843) (lf 1351843)) (node (lf 8657575985) (lf 9371810779537410097204) (lf 8657575985) (lf 8657575985)) (node (lf 131407277777123) (lf 6051252709085342334988) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751809) (lf 1153030364848586822) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13423149208) (lf 3178821) (lf 13423149208) (lf 13423149208)) (node (lf 1417261) (lf 8412724187497681911832) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1144052858045317244) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167116) (lf 8560027918612425900046) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 1117024659453181980) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861148) (lf 1153019920428040206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131061) (lf 999883785980477466) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 116561320149032) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559541) (lf 8412526040109193527340) (lf 4362559541) (lf 4362559541)) (node (lf 8657838161) (lf 122057803939920) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609606975708) (lf 990882084149657636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 95119098552483) (lf 117661167542358) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027619828400288) (lf 1144046258828066868) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500754985) (lf 8707601870102859120652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 1071978764487606352) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5301985295) (lf 3342667) (lf 5301985295) (lf 5301985295)) (node (lf 15906218125) (lf 954855490448588828) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 8781541969884674048014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120409073901723) (lf 3178881) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 1080987066475216926) (lf 1466515) (lf 1466515)) (node (lf 8265136760400524181660) (lf 999897534305124384) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974951) (lf 8560027928508030550048) (lf 974951) (lf 974951))) (node (node (lf 2214846493) (lf 1035935128222482476) (lf 2214846493) (lf 2214846493)) (node (lf 3557138461) (lf 1117009267364134956) (lf 3557138461) (lf 3557138461)) (node (lf 15772459235) (lf 1153042462899437660) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 9445777891021384646692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912548903) (lf 139652205404286) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1026937276158738496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 8781541968785162420236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178773) (lf 8781713150650979549278) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5436219405) (lf 3293533) (lf 5436219405) (lf 5436219405)) (node (lf 12819243183) (lf 6862999529118679597084) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 98415686582284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363561) (lf 9445732842930482954254) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214830093) (lf 878296495806578716) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 954865386858692648) (lf 1466535) (lf 1466535)) (node (lf 123710025195735) (lf 1112516662316040228) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849851) (lf 8781541979780278698016) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 9150593962542034059310) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 8190993956846249820172) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680482238421467232) (lf 8781641067768174051376) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 57728185999397) (lf 131956697751652) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925325) (lf 123159531028576) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 9445732841830971326476) (lf 8255299691) (lf 8255299691)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p36512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425a88ec2971dfd43b61f883e90c4643b403d8ddca2373bdc03d8dd4a233446409a80f51d714466075904300ce3e5c00480fd009e3ae488bc3fd01c5444e21683f307e20fbc1f48f9b1f323ae4311843d114a3e7446987e9222344440675107833e441a887c2491f35440608481011b4543ae45b882c9d7709241238ddc8f9f20cc3e7445187e20fa421a84330862440422881211d76397472d8623114a234c3f4807f010235e471281391c26425c07580fd009e109c72c509787e60fbc84b4ebb88a204842188433221e050409a8fab21d63aec45288d30fd2444a88ac07f1bb1444e21683f307de444407a80cea2230cd414b860d047a002c034510f886610b40408eff221b0074885c29700d121e646a8878a1eb183411e80130819114621a8433220210c421683f107de0fa487a90fd1cbe397472d8e6122061d4c3118e59115622dc43e910b1c4a152c28b84af1c2603f422884c0a2170fbc1f4853b21ed442680f84c0a20f096c0e951058946145a881c4a30ea6151c28b5101a202092472e5101847e09041248f3d1f5a43fe14b860d209d43d63b48431086610d421683f107de0fa487a8623115622dc43e845100fe020487d90fd1cbe396c6bc87591cb2043426050fd885a43c287dd0f11c491d662a48427022e128c28b84df09c61d6487cc6cf0e7943de08384c0a1eb10d421690f11cb943ce306823ca1e3007403350ef895e038a875c3f107d243ac7d45043884e410a876c3f107d23bf4875c2490c4543a61fe83f921cf1b9c3718510a1cb0ffc14781a3046d3d862b5856f1ec1438e17f86b30b61228e45183caa1c30a3403450df85c2075a86ec14102923a423f7c8b70fdd436e0cf8268a1b31a0c33950d7833e08f286ac7530a2d434e0cf81d4a1a3188c867c51910fd43361d583b1061d432e1fd90c985be0b7400a4ff39fe6188a863c5331bdd43163dc86650f65207e446881ea187430c86285270a663f52862d0c31f72147c7e050c38a5214fc29a8fb0a037109480d50c1807600e419780c2a17f04ec09f830ea17b077c7f050bb8846012c7f986208a33223445645158a32100c28a50b9880a102c28950b7815e11fa831c6e30726418a3b1c6e30ec542d616c832505cd42ce17c82f502b142c62a484e290bf217c1fb50af9082218a856c38d076d1bde37086f68cb71b8432d50ab8dd6393a81ac6e10bd240d237dc6e10df542a619590a7865200da852c8d5114d403e370900ea1470ccc80750a1871a1e5c1de48d991b6236284fcd7700fa392284ec5e90075426e24f812b019942660c283baa12f0224066484191aa210284ac84b1149424e0668ff70f89196e2f7865aa12302cc847c459090142363e788331091422e0398f769057236c41550898baa421e0f385b2a10b15e435b50838dc2179437a50818dc20cc436285eb0de941fe1cb8670a0fb0ca41c682c5076d3ffe1788fff100d41ee0868d92a0f31b8c385875ea0ef0b6419086d105cd41d68358206901b22ec40650738c6a1d02838c83711972334465506f8d9a1cfa175c2d905d541b6385873ca0d7203445d88cea0d30b6419082e682ab18cc0eb415182a20c140aa50678da21cfa41dc70b0e7d1f063e0883a913722ec44d48bd8dc21b2c19386f48f871f0c45e8696a0cb15742d950638e2e1d8a410c7c310420bc2830c83710172334405489591b6225282fc6af061d417637183970ec61d94357905b850e0c3a82cc0b7061d415e16d86e30e2e1ada174c2d905d1415644a88db100d414e3858760a0a3181c827c19f046d41368248094a09706740f95049908a1f8e45b87e28e8b12a407142e585b20b923a0c7450d361d0252eca5d15e60d2457e50478dc21b1c51d50458d9e1d0a58cc375074a0bc47ff88348b1f1b8458c45898dca07ac2b085b0877f162434e858e87770efc17a83ba97ef2fdc632876f18cd410e08b804ea0831b4c2c3503f875e0ea418748a3908e17143dfc7bf114540f6133842900a140ee4549039918e210a81bc303076d40d619686fa90df210446a886e84f309e440ac2f1102a233441243df87820f7a819c6e10cb70cc437d446f8dce196c206845f0a121c5423f83050ec511a6234869f08dd40c634d86ad08cd40be1308050902f22ec40b502d83ce16d251dc3310df128de51b8a3a963b0ccc37d4b1986661be258bcb1d1632121c58b4a37946e28d62438a34a0571b1c37950298166143c1cc847f0d5a1d8a7f7c06700d200ec01c80b3072a0cbc7f75027850619c2812c41b0ad61882811c321077140863e5901f916e21f280ec41b0ae60f2a80dc60708194066300840ca02f0f2c0dd9015908e20164468804895712ac35b501384be190a808c4af0819403e36286f6a01b07f42b781b6a0170a040345009844a00ea803c32f0451401619583bca007235c45f484b91a6212a800c00b00753ffe46d88209ffb085c01d4ffb843e00ea3c5c3990e161e2a3e8c8d30fa13fe605f830e9fef234c3f44ff58fd623543e94ff3915a22343e64801918e20023c5c6e30a0e1e2c3b14ff1889219d27f7c6e503ce0c3a7f6c3930e2e0cf27f5c1c300293fa61958fe78302030a631c6e30cd631260f785b69653318c2de8b28984b079c2d84a39891a121c51c8fe51849311662285bb18913f96055847e9fc700ac1f14fe18ab2166a0dfc1bf0029) (ReplayFast.packedGroup 6 0xdac19a9097153a3852031c4a3084e145c7d5836b01d6138c26f86cf00c53eae21383350c1a43d42068665136919a640d8437085e10b41f883e90cd23f047de8f050e4e0e7c1248623114a22ac46988b70fd220b48788121020210dc21c842f1f7e10b41b58fa50952425c75f4fa5866a109c89b4a9d822a2a7448380e709be103404686cf1f5519a6334842f1f4710e47d78fc88cd3128c40d842d07e20fa412486691f46188c45288ab11a622dc3f4882d21e204840a48101073a109c216836b066a44dc21c842f221d3e8e21c842f085a1c9c8868fcc8cd3092440d8439085e10b41f883e91e1a3c2c3938623114a234c3f490c10946109c28b806b00ce19a47d2481b887610bc40d9090812f017421c843b086e10bc21680971a8e3ef47348fc91e12128c881814d029201ec6f484271f461cbc19e9136812f017421c843b086e10bc21683f107d2092404b8623114a22ac46988b70fd220b4858842721f632bc6558e651cd6389c2519103073a0484080909706d6385419a811501ce138c008808d0e6a44f287dc3e907e2092431188a511a61fa421b842f21f63c140808427085a43c4090804f212e045475f50fb884e0fa41f882490c4622ac45b882d114a234c3f48439085e10b425190fb073a4454080836b066a44de14b90f4a22b10b4878810102420524887d0971d8943ee21c842f085a3c2c88190c18242052474980f5212d42c602e843b085e424402e881b90363ebe216910c903710e42178fae853701ec6f5409780ba10e421d8437085e10b438e829b084e42c414d871d00ba10e421b842f085a025c8868fbe812f109c1248439085e10b41f883e909463e8c2718f0b01d604541ce8ec50112007487887f90242014413590970fd2234c452881b0fbe188415881f5006e096c05c8f470362025a858ccaf1cca39ac251914085370a6c02e4faf9f5e37aa14dc43b085e0a6c848cd7b00f6389a14dc71d086e10bc14d8de500f63c1214dc249087210bc14f842d07e20fa48488deb053619fc6f3856b204a22a4421c8c710860f2a848c249087210bc14f842d1f5e440c14d81490cfe01ec7498f0701f23bea7d7c07b1e150a6e3a9829a9f5314dc25e4fa7814e43027d2c00d0819229e45388d510c50a6e3da87af065a0ed40a6829b0a2e102c3394fa3a206052c89b4fa1860a0ed27cec6d90d6d3bee1f983f107d222b48124ebb8dce424269ac09b0fc3231c3f04d338fd2234c41f4d31833e075a697c3c50c1e103202ec05d0e3a10b475d8d2f1f36445412487271a6244ec56447f791a61fda698cf9f084e10b4251854709ba138c0758117022a3bdc75c839d011234c400e90f10ff20484028826b212e1fa4469881b0fbe0ac40fa803704b602e479b82e3012d34c62a384a31a5a10b472b84411f3a440c3a9913e9a5f01742168435086610c477d910f1f4234bc04090b09a5f3e8c38e814100d6019c01380251a5e1cac69a8d331f5a3ea47d74d2f828234bc6988fa51f4e3ea6866829b0a961d4c3d9819106660c3a7d0cfa10e563ea2858cefd0e563be277dcebb20863bea780c4a321613bee75d8427086210cc21a805d0e3a10b40408efd1c4a3bfc77d90fb0e4e052c89b8f00a287007401d5141a2061d4c26e913fa122144289ecfab081944de25185470ea61374288908f8dce423a7d5c60b0c121ada75dc05d1d763eac03f91149f471c9c3948fa2a22b3e6c3958f96a21f39743958e589f5737743958dd69d7701742168fab221e3aec88a511b847a002c0364ebb9d761c741f983ef07d2128c2a484e301d6044c88d8dd51d72022489e804aa23710d489b911aa27b1f143e488d3118e1fa43f080d10696026a887c42d221e4456564911522773e6421f910d1cad44e6866830f0de21ee288ac4312229443e7d5910f226a44de216911d828243c2887d10f00fe3772887c435221e446e03f8d78a21f0174393843307fa10b40a0807f1bc243546ef4faba23601fc0408da2959311447ce843d1f31114621984311f55018e251910320da145a02fc535185d017689b8451223a443c03183f107d23e6c72b862300ba110402f843f114a3e747cc88d30fd2410c7cb91391d72044402684af022204e421690d501ca1d041168ac8a27303f484b513788a2018c89acdd500e2395a899c4af01c944c60d2823ca1ab152c86a475d8eba145a897c0c1043600fa896c69d0d561d0a895c6c50e8544a612d8054a24f0f1435b51218c1a440288ec06308a2447403a8e56a2331834206510184b6413a6c7c19f03a5018e6c78451085a018c88c81011ded018e2288d8f221e018c8909101085a019c0048eb9222f044488b804ea24b2c1419f8afa80c710b403187f9803a01a2031d0fd224244741ce8451221e018c135812107e20fa47cd8eb90c4605244538f9911aa1fe440e82b103ea00dc05c852b02e5448687e8451221e4482891c32b0769448609083f107d23e6c88fc623114a234c3f49096a23b114477b51138a4613026c7c4511b1e444c87e81351baa03e475c51139b1e3aec22890fd220304840a08135222543b600590f2a1bb0fcc1f488ad915a22343e6804a9b1f4404216801d00ce3aec87688a511a61fa488f8d8f21ba10f4216801d00d2447414b8ddea23b01ec88e50dd9df601ec6ec4d8f8292437403d8d8ea23f10b400e80670242)) (q (ReplayFast.packedGroup 6 0x213a42bc8d310ad1ff646987fc8f77234c3dd486b91a622c242ec8d311051a5e462869690b7230434b485991861a5a22bc86d08ad215e435845687ef216c1fb485590b20fda413c85707ed209642e83f68ffb21541fb42f1904e0bc23dec82505e1066e3fe819a800f1ef400347bb8f76001a871c41b21e9428e37090a2a06b1ea481a50878dca421a844c6e5211142de23090b6a0a71b8c82950838662420a832c6e520c941f63cb907ca0531b8c814502b8dc240aa51dc6e1147540b6372902c87c70f041f14fe387823f8a3afc6e30ebd1d9e37187668ec31b8c3b044658786119237cc6e10df11bd637086f48de71b8437947658dc61d92047c2df011d0b9e16c82e68b671b942d94c498dca31222dbc6e50b6d16be37285ae984b1b9461245b18dca16c22dac6e50b690f861e083e087bb0f041ee4563878a158a7f2c6e71fc911f6373847c890b1b9c242447f8dce11fa241c6e70905009e22680268d531aa487150818f364202828c25d20a1411e2f29046a29f0a0409a806b080a413a8a6c029088e402a444c8b71111424e02080f30112424c025514b858208da8a4c255209d451e37585c6a28b074c36a9068a283111420650b1894e42c289fc19f002944f6187913b8182088401b51158e922ada3acc7590442084485f9115031144de23b83f707ae215c46a884ca2630fe420184dea2570a14825511f850a0c3a45cc88d1171447612a8281033e08d482784050c220cf4035511b8e921952870c44d21c1445685f83a705720c3c0128064a2230eb487fc01f21fd443e1d3828b059943fe010830ea1fb16542e150fb8892128c2a48512a1eb0f2c81d8620a1bb089401f50038c1a0a0c11b48238e56130214cc2f10d2e400c411421d843a0c3a013c027053201a2860c145061d42c625286b695932b2421b84391f7d425e113830e9fdb0b8c04d482985e220f44144faf8f6a44ac3db47eb91aa1faa7d5c2970fe93e9612d90fe9f47183c8984a9d895e052454e47c791aa1f1a77dc3c308193b2611f90249b27043407a8e1697eb0b6c7f64be5935e26ec3b889b6963b0fbc1f48ab589860f2443ec87d116e211254ec4c901c52a6654c8def01fa365254cc0f9021e3b2254bc33521e51c5638a876294671cac311422f845e10323f4c293061d1d6600e8036867b0b6c1c8833c8903120408280ef020e364a240c481021e03f46c444819b4e03e474a43f38dc22c72031c2db06790176031805d087610dc21787e91cca39a41f981391c2a03d4217843b086e399409c8e15024209241f883e90902398c395911e890310bc21d84371cca10e4735848102723854090824907e20fa421381171e021c7488f4481827a0924657842d07e20fa46bd90dd0c461c74393872b1cda398c2a58753094614442408efb1ccd120633f87b5090205dc22c84e087e7017421c843b085e1fa473584371cca018c21683f3021235ec3ac810d1cc50fce02e843b085e1fa47348249087239ac21b8e6500c610b41f883ef07d20fcc6bd87591cc61cac31188ab143f22dc43e84c2917f096c456c19f04751d66881875887e709241f983f107d222fc731872b115922fe21683f307e20fa48818e6d0e4e22b6456862291331b9c240482d919a22623f4c06300ba10b488687e89037063c0c587f786560eda3f4c439086e10bc216911d1f7d0f4e45f869680c7017421b842f07e20fbc1f4806307a63ec47de8f050e56041c12487e887a7017421783d308763e8c73447f58c1a19ca1e9c06300ba10ec21783f107de0fa412483d30fea398c39581070fd11fd63fb842f02921fd407781071d791fd6216910d049210e421783f107de0fa43fa8fb68fef092421d842f07e20fbc1f4810121fa398c3fac72b0fd3188c45588b710fa14dc2604669801607521e9c24900c6017421c843b085e10b41f983f107de0fa47818e271e161cac31188a511a61fa41e9812102923a4c07e91108993002403344c7852e183488d43d380ba10bc216843b1c4e10e4785829700d5025e44787f480c7018c2638555098e0174031881b0a3a13241ce8097020210ec2178e69085a43c409081490fee3b0a04bc05d00c6206c263829f077613241ce84a3087210ec217842d012e39ac73687270202109c1e9890722310f4e21384d51372446204bc05d1036131c264810100ba018c40d84c7053e0eec264839d0946109c21c842f085a025c878812102921414334890715362a5c20683d30cb22a62334c4270a3a10bc21684d50cd21c9c5fc89b917ca10341e9865917e919a63fb8ec68cbb2b4c0b08a32899310e421d842f085a0fc41f48f091e1a389c78582490e4e0e7c31188ab116e20b4264836b21e2052407a8e928993128c7d244c780ba018c40d8437085e151c7828101085e10dc2a38f05073a10ec7328d4108723efc14f86690242287c32e84c9098e2a5250fc5470f5a1eac1c583b505f20cac0a98483022a2ad450f848b157d19762a3851d1e0a109c21687f71d7e04544838a9b081a19743fc47f7a12e02f43f487f702e519a621b842f087643f473240979f9a1a443938a9b09aa2fe2031c05d087210ec21b842f053e10b41f883e9012e0eec40d86691cca39ac7348e271cda09241ce87270c46229445588d3116e1fa441680630242040421b842f0876399425184391cd632ac6578427085a) (q (ReplayFast.packedGroup 6 0x4e40c752af87660b3a956c86108a54aae4278864a553151c27152a788860f7a952c60d20214a8e3008672a52f1b5494b52018c1a48028fed1fd09f14a8612285f7104a49d294fd015036d4a6e12b929aa53b46bc1e5414b8296019a94dc28100a201a41ff800b046d12b625686110819209628c8824a533112c033529783a20ba294ac6010cf61d4c3365293a1e20e543fc414d889605348785291843e075a331c4470046198a947c427022a013a946c41923ca21f48da528b862a1bb2944c121019940368ec901520194a1e2b590e2a4a3022492892690fbe0fac7fb80cca50b106c1e4528389c6137c367870d0d6d4a060449258a4ff1c5c1c98760a4fb217427c527b88960524878527984ca01427d3cfa7007149de12b8050a4eb15cc9275273884a190a938c14d00d549be00e900a90df0f244378490a12f084c84b526d8d121912935c28123c1447e033911f00d149a69289267a0920f22932d2250095498e0cf825d03a9498600e90da8fd30a3c3f4511f872a447a92fc01d1ff949762308898a36b14948da41c98392005292dc2f502a549660929257893e03328a8c43922a143060a390c0a4ab002c0eb524187824902929c0890129494605e8094a49f17dc3105159833e4562926c6012021492e0d28562a49308dc11d81e5248f0e3c14e48d5888a2352922c42904ce0152921c42904be014a920c601228148fe214826500a548f61498064a477007401c41ab8356026a8fbc6cb23ed48e60959092a46f11dc9135235807648ce0059218a4631c4419e522f8282112c878522d889a009c85f90f0a45723341f352298a9a138a913c4390b2a0f52912d08d0795181630292238c061ada8fdc42523f54886322840d0e3a1254261521f8daa0baa90ec19f2431486e04480f3117548660e981d50b0a0b9a90bc6890e6e191290ad0db01722164909c00f010e074c908c2e10131483e427887aa41b1efc2e3520b88ee0f5a904c00b006d481e3688646a40b42c435b8605081947ce22686790c0216048f9520384b2190a900c297047947fe2b283caa3fb209c44251fb8c86191c39b8692a35b10e48d651f989660cec07351f7864e1bda8fac00f03a947ce56491e8a3e3129c2548062a3df181c12c8236a3db12c435b51eb852e41428f4c4250c7e3bee39c873121623bec35b4b7b81e62dea8e3c60104c6471a8f3c42904be01428f2c4190791198e1ef866307b9478e2238068a3c3096411286870591442e226910aa3bf0a04032801d02ea04fc09d88d3006d477621291db8e6e18fa8ecc56f079546de13191b6a3af0c8c17351d586461b5c17351d38f721edc3858766a3a30e4c38b8766a10b15fc84251cf8aba16c28e6c7870e7d472e1fc84050c8547260338025061d471e33e8642a38b1a1c2c551c3908a47063f1809aa37f1fbc1fb51bd8c0219e432151bb80c615943888646a3730a0482851b78cfa085c164910f059e0a1c7f7cff91fdd46d624b84bc9ff303047fc51b388f602da8c0c497230146c68d783c8a35b15bc8d651af909620fa8d6c3cb0b2a20fc42583d8a35741341e451a98dd630b28d3c6870b02190a8d2c26b20a1468e1c78062a34313e4428c88910a1467e367873ea33b128c221901aa33709840265199843e00da8cbc25b033e087c0ea51958ea614428c9c44d2219464604480f70199463e38c833ca31b02b40588014a3170f9401d4b7b8112033256cc1f505992b5e56c867f077e2b5c02d8b7895b32b6402d8b7a8c33107c39286268c2f107c30c86172313130c8c3c87d079d461612b9002a30720fc24c87fca023112480851818a3e12f28bfcff500c145f60118014a2f7107c3928622800f08dc11c8195066a001c3f680d0a2f30fe40275177a1fe00da8bac25b009945ce12b804ca2e320cc46e516f81d601328b6c40b0cd92b260d08ac8a2d70ecc0c85169844a0b328b3c19d002945961d986830599458e085804aa2c3188c1fa84c0a09716b4825515f895e23028aec7530f69456e05f88d2a2b309540ea51579172194a8aac49922a7022406851518b2a0f628a7c3d90ca6444645c8852a207085c16750db842e00da86ac1a303e542f61d39110a177177c167509b893e424a7f7d111006d3f8622283dc9f5711348784ac98af6167c2b1428d851a113403541ab83561eea54ec405046d28d6223802900d9238e2d281f291b7183487990db0471235e2fb82710ca923562d183de91a70844110830e919b111c0148066918f0864167485980460f0489f419b83362162331c01d1fdd11be331846e918b010485d48c384aa453a460c44921a91d76224875c9177011484d48b78dbe42f2458c6d708d522862468a348e9b1b7c7f0459d8dbe16722cdc6df0b350cde16983368ddb1b6c37646dd8dba1d323a5c6dd0e95034e02280d28197011406540d1808a0342067c045019d033602280cc80c3010c030404b8082012a449c4511591223e2268faa90b7112c54e4451885e114241ec4492205204641e88109067233442d47bd919a1ef2418c83310611fc641987f08fcf20cc3f3445791aa115a413c8d5104d1ffe46a87fe8fbb223c3ee419b9176066a448c8bb11251f6e45d87da87a7235c1e9488d91ae2242409c8db1025220e44688e2905f22344174873916e21ca003c8c7000d21c646388a090db231c438484f918e) (ReplayFast.packedGroup 6 0x28ec01f84850bc62282058c4030816063408b910d061a3e8c11d8a6f050609a433580b10322073414a83b10b0e1acc8bb4c0b815e0052335c30d14de0a0c0c6811708163e8c11d8269099e302c51d866b1a613e8e16e81a52161302e83482e7064e431251dc4a50952101c201802310b2432404780af1fc642c2335c21f0806102c0c6910d061a067c11d80b1099a29bc2678c0b249628ec3354c279afe01e46e54c23883a012c91c87c920720f2c99f856b1c9e01fc7334c0b894a128c8589087060212140c88c23114129be5378a36861b12a4253818d051b0cf49718190831b129c2548403061a0a5c537828d031a1cdc990918f265a28da539c52708ee302a537c40b0806132e37286e30ced0c36254818b231e482426584a30952062c859840b07fa08ec11c8fa305ba067c0d181a505060a5411481590cfe0c3405982e521621cd437792dd267e29bc1248a7184a6309a537d32314e229bc2438a72a67f4cf46e78d8300f237a299ed33d1ee601cc728533d80fe01c4734533b848e0934799533984924cd61208dbea41312a40c5918f01621cd499a44cb831612a425184072412132c1c88231231a056299bc0ad0029132e904818b01621cd426584e0816312a425184072656056418680b1015a4bec51b44cb831648242659335832612a425183fd080e0eac1d9804f02b20c3405880ad002a067c1158269146e4cb49905209831612a4205918f241208ea6decdbd0ae63802999c0791b994cc603f8e4ea65f10742088de6a65b1cd436984e0a6570c1c1ca8a3696330a940ee8b18a653022407a80cca64f006421d80609fc716a47f14bc786c60d245e353258862149c2295323945a02445a0532188160ff433d863ea5171afc9454abd8b7e2af298fc4351c8d4c7620e9238a617102c20193058dca1b8c3364fed81123fb27d1c3fd00a9309e1278db29847102c20187930f5219b25eccc5b17b20d2c5dc4a37a1e63e8c16e90b08cd719ac33087ae914328dc4508c27091230b2450c8a10916308a263c4771b950a3625384a907fa101c2018297051a06348c7904311b506360c692e3098d4bde2fb84330ff943663a990d889fb048423884fca3bf0484289513d82420642413c4970862209a88ac3db0ced139e00c83d889c313841fe84e69fe702c4053803891031c4419e440f807200ec0f29006800f103c76f88811fe644540038050a22b095c7f9505da03e13127f9c40f26163b7a7afc74909f53d762139276881f103c7a14f5b88463fcc0254f55828604f44694f4d82261d1279dc47719ff00641eb4cfd895e04e42894759857608da207c40f1b7a01fc79880731c7e4bdc7ae8cfd245e3d543ac8f4d092e10cc20b8041260a0fdc80f918099fb17dc89e8f5a8eb3103c6de807f1e6201cc71f8cff19fa477c3ac91df081e36f40398e3f245e3d5403f8f3125ee3d7400e930519fe33f405f80c1223e149c2238f3b090611dc559817d0a9a01947af905d222944f600e8cff19fa17d412c82810472019411b83910276068c89e51df881e36f40398e3f00fe3cc400e8cff19fa477a98dd15501360d2c26153178e56130a8c8c49923213aa6303823a881f4c5c8218f4d260a107c2078e3f245e3d5424b8f430a424c6c1fc90f1024204d475484bd2622464298dc40f1c7e48bc7aa8f4320863d342908497083e4c140278051022208fc754872b098221fc43b85191fee188c8c885f702423eac7ae440f881e3d0a98cc87d0985103e8218f4d00f23cc43958257081e014298bd1e71eb5220679880811e8520c64188880a62b12f4989d01f10ce114a988c7f111014c3e3e2804aa61b0f2443e84bca61736f403e8f42a60b03ac0848dbd260a3b7c0818f4d2613109c0275305a60a04347a65307826a43c2982c109208636f2981c41107914c06007823aa5ff00e401d80a711a545e68bc87f88e1f0c5c38752fd889a01a297dc22b0029001e2138f4d24f23d6c39592791eb601340038f43081e3b7c03b82811c7d103e02680eb084e3d3420781111d52126455a405990f640e48f2400781d6109c7a68f4307fe103c1fc87f91c7e010c03b8edf02223aa424c80890e56130c43b8ff7232201640035279885249e297cc44d0ff14bde0398e3f25eb007487052f383be16f4102506183a607542ee88bc8c931a6c37b46418c820ffc32441e9802a43240f4830e8e1f081c83083a48e1b1c34387840ca5e318c42ef8586a5df0e0c3a552ed8b761d32975c00b03b123561f2802311a94ba6213811709bd4b9e3db87b50d8a28ea972c60d22914b8e1c38062a5c306141dc51e38052478a96fc789072e199482946a78d321a9c235433d81ae0cf296ec6010c894b6e3858762a227125c88952d98946112420652d78576075296ac52108a544762ca911c851b0a04306844d21c20a34206800b026a4b527f8c7531fe14b568c790f2a23b17143df88529187230c88e52d38e2208ea968c255033e102c25484a7209e08ec13f8062a59f14e422952cd88a64b2e25b861ca57f044495f405389aa014a964c11500a54b1e3fe88a50c454b1625484dea587151c8ca52c188e2465291fc117247d4afe09c818aa32b11248ca52bd87ee407c25d52bb8dc217c2911c6490c861c3491152b982264ac295bc3d70912025295ac44b0282019a959c7370a9a138c205863ea563)))) (q (q (ReplayFast.packedGroup 6 0x13ec27b812108e201b41f1826b0b22195a9a1c43308224ce68f290af259d4cae169837d105122b612e88aca37b1604214826723794a6e02883f92535208e0838525092e107c4115321883a0f228efc47123bd0fa61f883e904a2188298ec19f04694c2e1e4887d097511fe059847ea5a3160432052c5895e11e4953c08d08c948e6251901aa413045496251418946110c288513d88720f5a886cd3104d143161d0839f1de142ce1e0914094370b8c50d50938052111c1ee4cff86560ee25a6c0ab11312d1e0d781b106dd2d1692a8036968710ec67f4b4180961f2481c83c8966f022445d4ad78fca20bc1b74a718a0e0e643b24a6f94de38fc2b58e4094df15bc2b98e8094d72264953847e8f7b1b6c18f80a10f7928de0ce8407004200521acc35906be0d345c447d58faa28ac533833f14d528ae3ea834306922ce2353c41b082237a2267c2d9099e1a9c5a1835114cd1f565348b3706aa2d12353c4cf06960d2453a45cb85c633c2267c2db05b22d1c59b836314d1131e5159338861b4cec6e7428d898e37120c6c18d169a2d0c19f8b46831b06345a2834b167106361a28357166d02c60c685cb0162102c201828d0f1a1e8c98587d50ce50a36058818d0e6a0a34267818e851b12a4251918f265629bc14b828c85232fd4339428d814e05620c6d04316820c342e580b1094e12a4146818d0cf629c498586d30faa28da0c6c30d0952129c146818d01622b5c1d58b410b96236c14886a71ff12d0627081171681308e5fa86768c4f02a405280148c3f187c1f6862696830c3405884a7095213840c6828d03022b5e3dc90c50cf6236a564cac918da01e46414ac980e201fc65745cb8d420b6c53782970506410c51d44cd85220a5418743338b0e09742c5430d899a02c482183330df219fc3708fa30952102c201830d0b9619c4336828317ea08ec5648297147642c2564cac90af209a251dd34526910c361738fa3081628ec85882df05b629bc11d8283061a09a4538c737264128ee2cf924a899b02c425284a90946100c35087350d921bbc36586c709c24c84075811702ea4434266933f0dc2125420580bf0faa023c1868269046e065451d8a7104a64c749a5856b1c9d29c66d98d770ae62b5a51dc24914764d0c2b58dbc947701c403f84231c7240347334a2b84964cea3eac291052a3fe2186c30d005e34c2266c0b10e6a1b2427081810d421b84205840305061a0c8b287b50ce2079c3aa8ff8861b101c89f428d97ea4b8c3d9418d87661a0c3dc40d183fa0b8c0de40b18162100c254818d022e443426780eb094612541868a7101a24c842bf8585241103460c684cf022e100c20584a9094e4434146830d14e20a7c05886a10d32133407584a3092a4cfc46d826b05220a5451582691476106c3ea80791ae219ac5a08d810ad62cec423883f0a32207c7fb8627019a03441a28121056206440fa8bd9876245da5a0c67f2332007c89c4b3b88362d7a3eac41b1bca36446bd812b011222ec3f687ef20721f549938dd511aa2d7c6f34a3b853e4cfc038807f0846399470a9093024206441d88b4094570a7c99f828d0476067c59d807100fe108c70a8e3905c6424c5158a3b22792cee14f933f14562d6c2b98db700f235d2538c29f07fa08fc5ac8249267d0c3625484a7031a0a341fe84030816045c88684cf16760c3411f823905062d64538933e96b319ec96e4b3b8952129c0c6828d01621a8434c84030816045c88680eb094612540cf92d1047608fc12e8b3b16b24cfc6bb8dcb1b1a105421a812b011222ec3f687ef20721f546bb819f047643cc12e826b267e018400b91991b9a2d7e2b583ca96b32cec0cf8073082e012c7088e4d0f8a02248498ff701a2048419a819104760ec41d5825d168345dc10f8c229677371c98e8e48861b02c4201840b0952129c0c68117221a133c26680eb094612541868b3b07660a0c341819122ca19c43dc8121067a07d42ec86cb0d8e43cc0ca8b4116b20b8c7a28f411d4638e46db841b24712d665af841b17b22d646db4bd98096424c3e68ea3100a06d25afcbd91d8610748494b41850643cc0ca840b080619c42c88117099a12a424a8b4116be2f6403984172126386a5eccdbf1c0215bc5d44b5f882a2d64003856b11452d660da8805108e40725a0c11716820b8c72080731b7d2d0626782e3000e15ac5ec4b3b84d228ac59d8b4116b201cc1718e3496b30b8c6d94b4185c63caa59dc2691476064485982e5167528ee1d882e50db21ea45a04a2b8d8e28ac5af848d16b10c3624a83fd0cf64c8496e856504b24d3a058c403081612a40c68117221a133c26680eb094612541868a6f050628ec7d180b104764c8412e823f0aca4d1c9a7d34b1b8e35dc6e58d8d082204ac04483cb269b34cc066534ba63a392420b9264a63b01cc7b7931d1d5d4d266878ca300e631d29a3c4a909461254904857921624d169a2807100fe32aa904c56524124d0a9a2cc7f00f231aa9a1d34300f236dc6f28d911bce0b8c095808903fa03340de88010fd94d0e6bd8d751b0210449a0c2e303fa4cb61e59323a02a06f2904c56500e201fc71c8e6705c607f40de841d100a1f340254fe38af242c251dc6e70dc22282335c0891ae102c6205818d022e0c347d1823b14de0a0c134866b039a1334058840b159242c418084a50946) (ReplayFast.packedGroup 6 0x510493d825b22ea0144213811aa883111c878929310b245d405680d502a550ae208942b1b4251046e8944b886651262a0944788a65116431944390824c0aa20d42b1b42373c46a8dcd08222cec81c8865285a372c4668121029249446c6542d886214bc229542ba85a0f04a11942b108e51041f28662a8832ceca0b542ba85650fe1f2943d8782508c331542ba856146420894170ad602046d78249249d50be992942ea82f02046d54d4f888e505a54bc51924ea464c6a74a33849228ca069ca9701a550ee6d680811b9d4b1e2fb92c6a593001404d4745814e022c3a251bf884e4b2210ecf471e823a8c8df8ed8841f083c10e50df832a437c04d5439822a12a427251bf8bee46faa1bd3fb10c150d628c862489f3049424f84f8a8673cfc7518045024a47f28dfc045093e46fc94050d190461cac86851b5820646d2a18c4a901c947f624b852523f949c618787e924e14fee02293faa85f02046d4542d810236b2a15c29723c550a61248b6681bb0e4406e8152a84f00747d390f0a79b109c9e654258ca621ac4525423803a4322a10c1db20ee0b3aa0fc105021e3c0aa0ec41d01f6506c0a5d02100950096012814aa837126407d84c0a8333a8c2b78ec0a82f1b94373802907c5505609a80e4a82710cca08c53f08a5503e0848b4085130a2409f8064a81b4cdc01f540ba3ca34cc8c85409886610c47e94223875a088c167508da3ca42348b152038c0e480a77fc433085e3bfa78fc5210a723c7aa03c10b1e21501637283e2a66f088411291e305120a14466844707824bd400e90c927ae0f8c3728589266d500e00e940187ce00ea902c42524094f3e1fc93cea7ff10cc22953fd88624fee24f87fca5d7076c97582bb00d14fe634392d0a7ef126424b8ebe819f127c09280cea7eb181c1408238a7e7007480453f185be0b6c07353ef8a5e15147ea53ed8d0a18fa9f5c44b27d30524033537b80964dec1b344c9822604d42648744a7cf067c8d153e5843600da8f6c85d09ed12ce25991eca34708ec8d18236a7c70ff42058646a7c31bac24953df8026074a9eec6d505d14f6e34d86ab0b154f669eb83e2a39342fc8e453d78dce02cc18752bb8dca4aea7f7d1e1059e09f413f8feea7ab3fe401b53d381e6032a88dc43d22354cde00e933711a54f46366858aa23f029c88f50f5814e030a58cc317163128ae20f90f486b30d6451552f7882a4bda959c42525654ed621992cea4a303b4928461787ea185a83fc26320fd4dde20c9180a5c3152c9bb4f3b88763cea058c54d016146ce19092e0805700ac8d951a784c6469a93ac41b24e94e1612e93b48ceb0e2c33a44e78876139a925c37f27091a9e20e86a6a2c710848b1515f8272457a8aac0f722a922de2de88b6915b181c456479d8f3a428a307c60f249542de36890b4a11f02ac84750838dce42da65cc6c721050b5e16b8cb8a79f101432253cd895242ca8e3d0af0795462e011918aa0ff109411286870b02076c8e381d5033a06843208737279a002c83f53cd87ca16dc8fb85f0a0ff41fc01e53cb814e055a8cec3c123394f26254811309c54f1e0be8f4ca0ff428c2f94d6987120a726adc6070c89352e10f803e9a431b542c34c93a0fe19b216bc2d71925341609b83a7031d15762ae85cf1849200605c809885af2004028804d084e03ac6ad82d70fc621148f242d785ae0b4404d48019002348412b8c93992601cc6a54ce981d6013a400d3c704be35a412d8d05047e15cc16982d505a206ec40190eb10021cac6ad904319d20e74080836690032004454861ea78f01c46495275848a49d29e2c41108664f0e8ec93c1a15e114a9dfc1032519456e9df803922b600ea9dfc021003e3fe4469803ea77b14ac23b843709f14eee5bd87ed277340e499053b784d601829dac21f033e16040ea53b38b2a228a9d8c28126a14ebe11f842700a13ea620c8fa8a75b109426f52738c0e49ca9d5c49709814ea620691278786449a940c0ed25014e9e3068238a74b03b492953a38d921bca9d0c60d0d02409a9cfc497086e1ff2305c6710cde0e64305939d8a0e1d8a904c607046d463e213920881bf037c8c7529fa53e0f2a9cdc45908f919d60bd8cfe8cdf19d4202866ea2cf0f040169166a41710dc90552e585064b929ccc6d721694e5e35e85c1272b0c74376538386fe4e0a9c9d36f0d254e462f59032a71f1b44174500f8f3e0cb4807538d89aa155a9c5c21703a94e261cb8764a70f1bfc36e48c78d16231a7aacf55006d4e1638386dca7071c1c27986dca6ff1b2c9bf538187160ee2193c32705cd40c68189044a6ff0c9c37c537d864e1b2c174537ba1d61f2a211c42300954de61e083c31699445e09a8111222e013c00483f900cd3fce01d8ff3212d4dde3ab81430a2d3fd609588bb1fea4c9a9bac32f061d4dce32d83f3006d4dc61cf87290f014dbe01c85ed006d4db62048676a6d7096c0285369824211c427c5367864a0b929a3c2970d1d19460148869268e22e41fa8650904f104c4135365803245429b1c4130a66114a9b0c54108a54d7e1ff823aa6bb177c1df535b849a012a9acc53317fd4a6e12b929aa6af002c2c483dea6ab008c1ef53538aba16ba9a8c01d0442084485f80648267022c09980e2a69f0c8c172534b841a06740e953498b0a15f435b5347888e21a443088b910ba)) (q (ReplayFast.packedGroup 6 0x7269478ec302c30494928414d889649ec8788ec3024249420a3c42726d5009600e8411096e14140b0814703923b9c5208ed528d202e4798821f004a3eb477640258896053401294630ff1310624c92f6948315cc8c98ef30bee089e12790e28393051c0e49193044e02e46208a4108224074a1b90390bee21949928f1c988302e4225927b21e20484620901d286e20fc1fa85f71fee3a74a05808928563c52620ce8d2606502c04488451db61f8c2138ce9012929062088ed71f5a3b72113c1470392464c77f8411003a00dc01c83e726de084c2f385ef044e505ca2c8cd118824be487880b3028a290297cc3f908024bea620c4112106022c520d2f90ae6290462c848b1881337e2fb943699a31fa42418cd12192337c23b89e8a8b3007401c80370bde4dbc225802528b21ad4864889911ea283ca2fc48b13d1505e208801d0ff20194200844b2192519486094170ae64be676e8ee31d1a13e62fb93fb10c24c920e4c01d28d2517c27c803528c2096c0cf92f900a207540e980a507f607227d6c5271f5951ae42385190c3d51a601c919907cd519e2b9929ea8cb0e2c1da52f985264be276fc5730ad63b7aa1dd3c12039505e5c082a917dd4ebe0f2821b1f4d48f63a985470f6d051e0a380811e6248f4a01943b23264ebc213928f00a208fca0b53af882251149d7543ba8ca029ca1d90f0a8cb087ca2f829328c7518400e92f8a8c30c94883545f8ff21014880523d8102112c93d90f1024248f2a2ec57328a948f62088541247a51462179446a5f30a3c7d3c30f04b63e9a91ed2511d593cc600e83e709f20efc2078f3125f21a3c60a44f9a2860cbc00e942707f2100402881bf014a030a0a3c081003a00e41f3801d007200dc2f3936f23325144a2c9403028e425c27c90f11f5601941fc840100a208fc11594171d43022c00a44f9a80610440a284f9203a15cc81c8a4110ca05bc22944f9a8063cbc7948ea10a5e50b423b886110ba13e20a3c01d25260fe42268051047e505c0a3923ca8b3112c0a68025212d51468648cf10ae627fa97dd2fb00a1512683586eca8770fe49b554378ae60914871542f85b20b740eb54178822505c80e85732072438c43285f7285a3e1aa0bcf2f1e6a3a84a1685f7286d500e21784311ecd3cc62b9856b1e614ebe229942d0a763de2865c56b13fd3e9e865805095cb072c9a741618a0a12dc208816115ca3bf42178fa71e3647062939446a27f2114171808923813eb623b886e9f4f339400e844b24f6053401290f11d36425c090803701723e9ca058f129f4f109c02780eb260602248264ae5896e104457280811ed23e1475ac52f17e711dc5c2c0bd10dd2b96225927b21e2048404092511d69290e219842f1f5905862088161107e40e47fb884b10ca505c7908efd085e114c9d78f1b0a423c4c213804f01d6045474d849f0112033409084ef1f56489c792416188222e1487883f900a2058479091d904b63b820b0cfab0d1e500c81680811ed23e2c7c8859518322b9401a816114852e16208801d282e33947788f211dfa47647708fa71e4a1a3c2ca9403205a281c89f80ad24e20e2c1ca8bf305522e129d7c44b275d50ae066842719d1505ea0b80811ed1505e7d3868f01023e2c7c8859507ce450c8168c18a75f0f9ca13536187f601429a3c2d905ba1a84359858703ad1416282943aa5fb03ac25e527184360834187525390ca4d82282c4b70a0a37142178da108225122282c01d0a0a02046cf8573048a438c2fb910b1b5d14162828411003a087c0408c6f24a60a5c6d785f7288a4664a17844b004a067c1479271064a34c40e98565047e438a929c01d288a1044a17844b00d13ea623b84f8988b17dc9fd4871814e0c3a282c5051b9a12dc6e2842f1b4231141358fa71ba217dc2ca865310e222ca7d3c01d089a019c764c3e71f4d31166e6801d082201a42258dcb116b50b4431887190822cea282c4b7082221c4a0b856b0a0a02046d18d9f28a60a5c2ca8dae8a0b505c2b58411003a02046d18d9f28a616542824871896e10440408da31b5610bc2b58c4504d60a5c6d785f70b2a194c45988b5214a21c492782ab0b89311600e819f13fb01a420084050896005411e806501bb02b406e4505a5fa36ba25bc411003a0f04223945128561fe4864866307ca12dc2828f331f163bc42b78541079640e443293ff052e3e42282c4470ff243c400e83c12192198c1f284b7077e10440408ee11e4207f42b788a307961644423884520720f8c3df87e310ca171c9928f1b24f6141474d89fd0a6612347898427009e03ac92949fd9e424d1c62244b7877e1044a2c8ec91dde3b542b5901d108e20fc81c851910ca0a5c3478ef313fa17dc97b93ff204a187425b93ae9d931044a2e85411d92407442388452072146480f886527fe114c1f783f1204a08fc026805101d6109c7d482971efd3b262a084112606211c42290390a32407c432845307de517c1f88ec8a8bf013402880eb084e3ea4796545d9e62150480e903910ca10442298433052e3e32a2cc26b010251642b5945d203a09140fe88470a32207c402861f05620d5c0de545da8b20a5c771945b8bee092494354599dbe15cc12290e30bee0a5c7915457a15e4072a2ac5f721c5514e0fe88a2a8a35104a1553afa75e3baaa27d445264951368579324a883) (q (ReplayFast.packedGroup 6 0x22c88b8ec31d5e3b1420d90431d4a3af2045d1930fe2072401286a71bd2371c6c88deb0bee022c7528de2811750dc6db81350492320c63f87e9022612a4004808b282a0f2419c928721c6211c6f385650a32083c31191f50e3a1c9c1168ded00da15341fc84e28fe3009485f80450392410c956841b0fe2233455a8fab10be12647ef805d01fa1cac12492c71e8e3e9698c901c956b42fc06292f88fe34ab420d8025217e410c0e487f12326217c24c80fd0e562ad23f8d0bf1f4a072401290bf02820484956904328161fc2956c025217e410c0e48fb508320f24422901f01fa4ddc9178fbca4fb21f49bb51c1887a4fea85fc1c91bd21a9c01291931bd647044668dd5217e48bc6f250bf887217dc85f51c1839237a48c98deb0bee1a9c01281411bca10f485fd3fb107e0f2281dc54909461d727efc41b1e563dd47b1901d1a1a20fa42fcf3f1f6e337c7b647f1808a106c7d88fb7093e17dc21e885f0fe24ca2753c01d00c93a962fb91e5207628ca6aac4b726224642622d1e510fa12da27cd01d0ae6093c93e44b7893203dc25e41c9804a07248c98fdf082248bc8219117096e13e468f8eb31f0e14cc54b8c4489f33de4a048eb109f23dfa25bd117245e12dc97c8d1f1d4e4b02622c433255912de88b9043245e1044a0484b725f24c944318861108240747a88c451d4912de821922f1fa635542fb9437096e3d2a7efd193245e10448e08fdf08621484a234fdf88223f7c21990bea383410c91784111fa250248e052fba12e00da96ac2490e56187a753d2d50bee50dc75352f9896e096c0cf86a300a20ffc8d152d588224b042fb8a97114a28ca960cf59255340742b9824524fb1caca354b15983216d481681ef162a0a9c5bb52698b2a281a92cc44707be23342d3813f027648ae84b8ff9007d07260e48025245e3eb668f8dca9dff09a411b4ad588624b523f4c1351e990726012922f1dfe1fa40e48fad08a3104491541c98fd20094917801d20ba434405c80bf15aa11a40e4821f00760f942418451245a508c6438c7908ee273a228c41108a248aea279161882237bc85fc5331e634f048f247e99dfe0094917801d0fd2442c208944f1e613eb61f88431286e36ea3f4c025245e007420890d10172072410f803b07ca3eb400e922f01722b5405f905d22c2007410f803b017e417485f817d02ea06748fe81d70b9a1fa40f951fda7320b9c36884e08393009491790d101722b5477f81c90d6a1a843599423191611ac2c3856b13a93eb66438fad18f145863f48064a2af1b4c22e846a95ab10446a78c7b1f5a32220e4c02521a202fc00e905d1dfe48bc916868f21ca120c1f381c90076303c1069271217e019456a839709ea3082872c3c1088e478c466813f217e07a40f790d3a1060f8a868c01d20ba51a401b83c1088e353c466820d284604fc8e4505d81824f927d3c1e5045137661c483b6839348bc6ec842f03913cc66dd8cdf1bf907269178c891bb2321c6fc922d039237f278ec86526493bfe012922f1bf6347e208944e8c4b106c1e5903b0c49345e1cf8f0c8fd71fac92c4d0d8bee10e43fe4cf58f5a0eea676c38d0ec933a6418836e99a309ac3374c41892a4b025f9d1e502062fbe82e8844970316b41f14b218342158a54bc0451881208e25192a88c2b17dc311422784b6434a10ec2490e56041c8b0415d878e185425d4145808a4ff2012c025028a320c6a48d11044e33e480e8a97108d05160128d4f0dc61b9c208815d043a347c6678d0d085e051469285f7044e33d480e85732072438c432823f285a114c0288d170a3a0fe41fe8510844f1a8c113421d8d4608740a2808119da17dca1b8ccb044f096c8ba805107f20ffc878833d117d08760408ce682bb0094638808118ed051622686e30dca0a5c3068676804b00940a28dc71ee6464c7ba84b71e5605362fb8573044d0516012814d083605748c98b21096e2fcc5c090f1284e04841f28bef1126208c2fb821d286e3cfc2a88f371e82149423b943323fa051424189e09047224c5f98f47048a208a5f7c41b24f62fbc2fb943705423a8a5f7c2a11d892e065f9842d07f2112c028823f1047106c10e88230bee50dc79f90d11e81208e7a38fb71f7e407443e8822843b106c947821d203a50dc41f85f71fee3b149408fbe9643464c34784b7077e2c842b58b8117de2fce7858cdf1db12fbe1478293003a3054a14922b13fe43241158015073a02b45f790a9061d2e062b5801d00ca2e04154856b17022fbc1c583b5054e0ca459244b7803a096c0cf805121ca0fe41fd929321e21fe400a80ad096d2c867e28cdf1e8529061e083e6896f3e9c9d79461006d05760a68025003a05746db901d108e146493a910b1bd5034e007808701a50576012814d003a464c6f584b7088e216452090831bca0f8c1ee843d0b220f940ae8de69483369420d82a11b2228fe0a488cc896f05340128da50836375425b86639bca14162958bf2896f00940a68da50896106c00e82a127d23642150c08901da49a20e4c59502bb15ac2fb841b0796438c45188470542455a0a6c0251bd23c246a3815d0cc60f947e184b71e8a0efc0fe856f029a3ef429581c91f6a15449468b2102ce00d451f44b7a88205767848f9b23263f2421c814d1f7a14ac23b81c91f6a106424b928d079221bc0ae927d107d) (ReplayFast.packedGroup 6 0xda42ff841d049a39040cf92e52926085c743856503a60f2c36a883f216a212c86d80170046454472e4e85803246b210ac2170cd2076c86d82e1292d082e10a820b061d38fe12685ff1e8932d67a78f5724fa4c821b4cd4906d232d4a078cb51a9253ac6a4945922b632d40398d43243932d66a48e671a920da465a8cb32856516403e8e2d1c7e0ecc742824d236e001a71fcd4906d250ac11f915b2206093471f515b86d251646a4867d0d123a148ad940f80e651a28adcd4906d2516433e86891d0a107403994eb00923ecc6a18d451f8e4794422901f29b218a4126872929be001c26284c31f76452428e8499057a09fc13e8ec11ff204e40c84e859ce2399c74193431d090da6a2c915b06d21074a0794dc86d310746a4945922b653742b283cb108e20bc024823f084a09341b4521d847e351412694cb000e030410b921ca2b7456c9d7540f8aca503a8adcd4928b251f4a6c8629047e01cc6a28d4329d6093400382172292067c13f921922b650cc82e54d9a9265352a68d1b1241551f66a48e6728b21094a3e94d0a99708fc1268007042e532aa68cd490212516420e83c9275e211c11f824d105e0da6003821722060e6c1b4547d9a921074a2c867d0d123a0ca538e84a8b335242ff94d91d0135266a4945928fa5344039806f28423b6478194d7849a4232a68d47d28b2352483f807300de3b64a5cc24d275d51f6a2c82251a921a1ca3e9421275e107411f82cf07660124039824d1e7e3d248f287290a6a2fbaa10c263284151f66a494590d0e1074212947d0212538aa3ed07f044a1a1c11f82c9059e0e9c039824d04fa33dc67c8ff9299551666a4947d28b25344a2c823f284252e2a68d4c7211a01f47145459844a10741e4884920721f3c43294090d0e08fca109458a8fb352420e907f29b615941e588490f9e51f4084804b29730934a5c547d9a921074a6d8565079640e443288490f9e41fc11286872812516611f82cf29760ecc1268e3928fa3912a10c68704321604a1093f89a93535c6a485ff28b201bc784545980e6535a6a4d3af29ae08942ff823f00e6351c6a494d105920b3c1d390bd049a51647a254d18bfe08fc112824d1e8a53440cf85df0b06074c85a90dca8b309f4a2c54d78bfe39a42ff94d700fa38baa6bc5ff1cd210741e4903910ca4ebc20e85ff29ae53bc112823f059e0ecc744941329763a1aa77c68b08a614fc74454eb80e653aaa76d2d3234553ae0378f06a9d31c2c362873ea9cf096432254e58c0e468aa71c04b0f9240e4a70d4cf0795052e20e810f0296537e3949112a9bb109490154db884a1a1c90154d980e63f0aa6bc433085e3a1c46a8e5c86d322b4303819f066a19140e9871d05c20da2a6ac24d000d52e6a5c8e20a9a71ca426254d1a9263d12a67c565240553361f283dca99700dc85e82cea9931cb435b4f5f8882127c0958f5ea95352a44539412a98f42347314cd18b223342a62c0731c61530e8fb86f70d8e075aa60c38d0ce552f6112918a850f0a1ca5e53c18a7e4f02a5fc2d905ba074a813c60d204d52f6145830ea9771a0414182c8a97301bc03e8e38a96f01cc710511fa23e019a42fc2d910bd52d614190f28feb0a0c3fa54b391b21b728ffc84123fd52c610b9400a95f0ecc3459168a95b1b842f1942f1ff152ae16d82dd047951860879460a81b007414492f5088e353c8f1940d07be0a143548ff8a1a3497c86883e7017e4392a54c7270c2918962b98624a94f504ca52d0af0791528e2968452a9431074912d22522c5527e2b98a2aa93b10fc3fe549b908a1f8c04e4a1f8daa42d21fbca1f07ed526601183e0a8d751ac1e55183a3064792a4bc0b9013952562b29493833e09549c554918bee1872a47c72728fd52362b9856b000d522e31083f108a552261fa84baa90f177c86e548584aa08eaa41c6d505cd52068fb81d6a8ff15cca35901ca8fb504c721547b8ae61c9c30f54798a7e51de2178452a8eb15948ac54738b2211249d05471a0722194a09546f8dc21b8c3db546da1923fe2a34d08d1f6507a687f81e8a8c715aca2a546181f23af2a2ccff921b551067fc90db2867008c1f3542ba11a39c2825c2872095416e887905aa853107429993c12641508e1fc8512a61f3fe48bb41c980520f72045c4e301d62d02012d30f0392009499d930f0116009420e94231ee53da685793fe83930724045930f1ee6009420e922f21a23e1405c80bf0a4e21bc87284771ed10726045930f1ee607240125423a8164c0a9fec10500954c3e01285ff84a64eba045c02527fa022c2ff930f1e8a505e12193aea61f48bc7de8d491a8e1074868922d017202fc7e490e5087a0f247cd883f108a11dc42587e307ae00040848094a38303cc8e0930ea82b1074a07c3cb281721243e794098212012a872c01d20ba48bc1e08d4f284643922ffc5ff27fb00949f4c24b275f1074a0745ff811617fa9d5c525275544162a49104a45b007482e922ca04b17dc812531981f23aba250c4a103c2066a98bc41d16bd4c46089943085ab125c98b419b85aa066a97cc11309525052960c01d1ff54ab61e281a1002917fe012807b1e1112762ff849d0ff942fe0f785b49fbf00041ec4ab58d9a1632308c611046d217e190830e8fe3345484d8cc0841f15bc94f41c980fa3bc2045c07f004b072401287f12326))))) (q (q (q (ReplayFast.packedGroup 6 0x33e331821724c20a14067801d25ea37ac0e482211b5e02fc872940084430a1497a80cf085a381c0e48e03167640e4432841b003a50b46fe93eb0542366a0e4d2f5050a10b40678e070836325464b866324c200740e4828904423fe2331cb55050a033c97a929b1b810a1694d866310ea498405f90e5042e497c00e8289245e10b406792f511261a9ca008221295a0a146418c7f1ff10a161e4903910ca529c229944f1bfe14745a8868b23a5088610b926124be007489582850ba6088243ac66316aa033c6db922f019e36ec2168dbf0836513a06ac87501a9198e94d866281ab00748cd902f084e2d5c81783f924c243c40539293003a0fec130919b25ea054c06a8015255a162493080a7042e497c216801d07ce3fa487a83e3059e0c947f292eb0d3e161a5abd3eb023521d61129143003a00dc8cd902f07f243c405390f51fd20c9413090bb03b5198e5aa842d019e1a9c43a8db7042e198c1408b568cc7369400e918b0cc64fac1508d9090eb0a0400e842d0d4e01a42258433019e21d25aad29b16a92d5e00e91e316c92d565ab8b5525ea033c9178dfd085a381c00e901d107e3fdc1408065024204d46cd849f26512d5606792f516ae37ac97a80cf16ae36bc2168e070836407481c8865285a2da46fe41c99b5e007405e8541054221bc6cd847127d62d5422383e503912d5e21686a7029a358c5ab922f085a033c6f48dfb1c02340c8ec4d63829a2d5c21680cf1bd2529c7048281295d2d5e5ab8b69889649ba5abc0cf16ae45343314b57819e4bd45998875a606513c81c92531b5110b60678b6910ea10b46b1841116ad10b693c92f51b82325c2164b57a4f236dc641842da4c2085c131842d050a2d5a6b1d26b10ea2da49179279019e43446dd8db72606340e2938f6890eb2da493c80cf25ea340c43a8c97192a4ec243acb691a06089499b922f24f2033c6b1841110ea4cba6b1cd03044a4cdc1f380cf24f22da491783c920722194140860729564bfc64193251911340e9378447003a49aca004ce1850247ba665c3c507f6102432293d10c8533162b793b290eb375443a8de490071f8c4014cb58a7614846d44b69a4de111c5b44c13882210646f14b69803a0a049358b659d92019243ac56f08ee359c1e647e789221f9c43a4b5596aa36ba331cda50cc637525aacdfd1d6a377a5a8cc89190e40fca538dfe966710cc2188dfc95df4d9c01f4a9d81de36aa461cb6515de16fc5b447efa3b215bc991462d8e621ce431693a8885b00741449261297e3fe21c8c13b21c9033e06788c30bfe10b41c881090d4a033c917824d19691a9620e8b4087231a941c880cf044a10b400e87ef006d27f66b58d6d061d1fbe00e926f05020194a57817d02ea51a489886ad0d3611aa216c6a524d60e468a683e684430074032817b0599083e9ee938f0c81033e00e85ff050249bc202844b00ca083c11f8a9d034627f411081f522920fe4216914d25ea2ccc5aa80cf00fa0a0411f8239066a04848a4841d07222d447468ee31dae3b7460985950fde228c43385652946480c3448ee496a310742b791d9107e3fdc6098e9127663a721c8d4ab16a24302067c23f04720e4419a94ab083a093467c8ed91e8203fc8608ea3019e1fb481c91bb0795304e04493d296ab456ca65841d0ade01f479293b31df92cce00e85ff050249bc2028065041e08fc54e81a313fa08948a494d493fb08fc11c83912956452416482c7006e0cac053830f0cea1a241268d02841f49bc140801d00ca2d540fa8221042208944fe819505021014a55914908961074599820f18260484225841d00fa332c76e90c121363a32609c12119f23d04860909b1d452cce225841d182601f40908f1921362cca609c121083a3d0c6a28fbb253e430484d941896ab007401b914d0d4a0f9c93582810bfe107497a94330d16525c07f8b408d4b0a0400e8b5505121a948a182110442019409d905f026a01a4202823f00c608e25abc01d00ca05ec1634a9da4de0a0454e46a5a7e62d54a06801d245e17fc20e92f524de0a0420280652956048409a9143205a4d443528d63213633125aac28127e6497c2ff801d25ea01a46708b5716aa0074034840524be52ac97f807d16a12d5697a85ff24be4fcc00e806919c22d5c00e8069080a497ca558b5525fd2d5e225840523c62d5c03e83bf047e3f247a28f9b1f8608dc2b785950b12304a670cce123c64fcc97a9143205a1a926b3c83f1096489a670c01d00d2112c9f9925f0bfe4bd4a6c8b579e423c247708f251e36149c9e24b55849a33e25a8c24d19952cce6718ce121823a62352c01d00d2112c202925f25ea09649fa94ab25fe2ccc5a891d10d321a943708b570b162d543278b4f0b76359aa6cc41d01fe012c3e4903900fa3d148ec8fc2a99701f477054979e123c94a538f26a5ff0074032825927ea0e4497f53ef8a764fbaa3ec53d1f61417e351905ea8d3100c1fc913121f2138aa2cd3cf00cd50ce00e8065059a029ca15c32b0185503e074811ca5af043c0828e28a43b181c8a4819f084a4b5c9014e3f9c7e4eba7abd0410d6211aa71fc3691eae01cc037921d1c7d4a7694e9364a4fb440c8a2c217033e4514a49521d842e08fc2ff841d1e12067c972949303a63f242b286d507960b9c41f905d1096008c9b28f9aa2b709347a24f57847e) (ReplayFast.packedGroup 6 0x429430f462b8e6218ac39c93a89a5304f40a192709a4f03d404a44c9811203cc826932088bb13249c78ef51eee11747c094d9251e3ada264cf77082211747c08d271a523e4c75b84a9022604cc6e98e55245e007426492f9026a3e24226844700ca3e547b5838f08ee149c43a886f1f1e02e497d4dd388ba3e04821908b1ba53e4e044845d1f02410c6e980f31eee1044981883f108a21240398ff70fc61f3c72a809b009648bc7c4849f068e454a22ecf7708ba3e24290845d1f12125c25bc419021a4c3222ec4b7021a117225bcef523ca211480f8f7700ee14ec72a84b724f63ada22ecf7723ca211480f94e1083214cc22e84c508521cac7c954e19ba6011c9c794e1245e422c72a54e19f12125c6e994678216107428f930ca71f3bd46e9807d1eed11762999303188a211475b901f24de374c085937700e63e249178e5488b7117422d80e6a39f1caca3f513f81fa44fc8f250418836519a358c6d308da1ac48204b9386464e3a549c38b02fe055a543c5cd239d29fe53f834706c20d7c5494a7f950e29fc1b28b92950f0d3c1a68a8697130d841a78b88a9bb13a486151b586820d6c1a98b9297ef46d45fb8c6917f5355620c8d54a36b1d1c8da4bf18ee62fc2a6dc41d24c948a62129228a9b310441504d638842358a25bc419096d535620a924ea997105430a4c458832311256ac41315a951960bb94649e3f14ec78f48d78882235a974c54925d106862be81a0a90b067ca42503b828640ea9fcc26327f152fe20c83cea4bb02bc92e4cd798de335a6a3c7f11a8d194621e8650a507102c94154b58a6e52b620c949789324c32928c12324a1513e2098533097950ce095849f0a4e4682974c4a325d146560889172a2db16442388753232a11248b6542d970e016c57350d988924362a0dc28b074e0b1a878c21f2315426e0118ffa8b5315e484d41a1834216a487840df889a037aa0cc021003e40faa06c23f1ab5501e19a88ac81bf442c306829700160034206806b01be43ca888c2472119194e9b291110ca5477e1fe83f9264e477c5a146538b2a17dc21c8652a7eb0a0c6fe53f3907e212c5a153f18cca0e5c3b04bfd97fe2ff49f5c487180d4f4e004803aa677094c99d51b597ee46d4634c77318d146d63b58bf898d31de46344bf18ed61dc45f54bbb85720ca46ec4b9997322fc41a98bba97330d6c1b08b989b7b36f42b5856f1b7d3e9e15d8fa68e1310a4937455b883246d20cdc55b0e12066a9dec18300712146905885127794f469558f3aa4531cdc91453c5a7ba18fa9dac4490cee19c43a98694a7674f6c31f455d80460f7c2ae803aa76317dc9a8c41f14654cde09c8f4ca2bb152c8ae45618842506a0f5c1eb0ac216ca935c0cf06d1468621f847723422d0a545c5dd20551f565618abf0ee22ae21acc7d506b22a2c53f834115012a2e1a98347151502a605380a900cd43c630185629d77128c8ca8ebb107935be034839500cd03fe07f94071b5503fe08180ff1be1356692a803c9a030754191927121fe3a8265bc4250e6e2d62643c461015e023a37bc6c90ded2e5612a914c971b17fc3f8cb8d190e01cc3f88b95196d1fc6643807f082231bc0678d1d003a48bc5b4926b1a0243c409087f09a03007420090c8991f0b6c4564c87971a323c6358c6f245e347c6434c8f971a323c02b8b95a2b628ea5c6cc6f266e01e482186af0d421ad416d82d908da333468e8d5923a634043a182e3175a2e3439483451ade0ecc5ca5337999a32dc94d8024a4c312bc16d82df24c14c8e13182190b02076a26ec46b09b94bfe08990d0a5eb180421292d8a5d71a8435a846aa5230b7416c858125214ab60678024a53f0b6c16f811101c149be088804ea4d708fc6645261827203a292fc60729552da616d82df16d1480616e82db24013aa6017801499930b7416d8ea898df497c664808100fe31ba92fccc9053e020403c8c9d199a0092929c2db05b2489e4c6833f1341485e1aa8af0a3fb096c672c2ff05fa0b7416d82350476183414e4ccd8c0e0b7416d8ccc97230d5c1a28b90999b097c11d4cc9a42e47f403b8ccd00e631bc8e98cc924f2339480e88470a3215cc20a82dd049e493c8c28ceaa42f033c66651fd999a0b7416d8c9d00fa31ac93c91d3196e32848fe823f240b4d7c02851fd85ba51748c28cbaa3a709848a651bb85ba0b6ca5a517d84c645328adc2dd05b60964754514d842e52fa898c425248144ae08a90d0a1770f0416e82df22f9333666690bb00fa430463a50e587fa03a2868c4a927e143068f38024a177328c03b8ccca13715fc9024d6b820e35aa84ac5650c3914967dc85251f8140b693f8516a0434d6c81084c49fc7218c42094e09ed315fc7f14f43a05a4d4c2c481d49e3b100c2724c13883a304a413c413104e218c56a4f1b90961f7a772d49b07913b8e19291fc9d931a247644edd88264ed2764c7370c813ad623b8de49c0f454484a86209adb0c741004d6b8e5613126b3c44b2471358e085916320424602681c40124dd2da609a8067080603a25b2c25927e92d5e07c935a96ab21d46dd4b51890e114a453c8a727fd21d643a9236918710141fc921690eb213c78e46638ada230a216c95103622572144c0ab09050a162aa8c4e84430b8c0dd40d58b2a27ea067c66324c2033c8cd902f07f203540e4c17521e1)) (q (ReplayFast.packedGroup 6 0x42dc0708fd5275203fc4719399064a291c1dd81870302292e5538a77155e2ac43b6845d153e538c1538aab14be072c2f68228948f3f9c0708ab307160c1c16c90cd0236291c9cc8a48948f3f9c16c8ab3060e433408d8fd52732038453b93a901c23f9c16c8ab3060e433408d8a4711c603fc7ea838b2732013c02683f907fa0ffc5258035153d292e08d917927320c9412d823d05d24df4800869f24ce016c1f28b4d0a3615445258b17054e3932523c5b9064a3f9c16c8ab3060e433408d80e107163f5407f917926fe44a49ee82292486291c53c8a4f14c20a9c02d8ef51ca1291e2dc8a6f14a6170452b805b148d294e529805b14f944a616c8ab3060e433412d8fe70236013286bd12926cd3f9e559838b11c60c9486b840b1fce0392933d37524cd3bd67258ef51c914dd69ba807500f23c1a9bace67010238b2933ceef1c9e01dc7b8516f9e0a3bb403c8e2a99eb061c67a50d79faa238c86b93669e3b10a431f40e1864a53bc0704ee387f23c726c9ceeb1e0601e471441c5946e378a02ac0eb1dc64d9c8998ffd19ba41ec02a81c5002a1004203851681c32acc1c58fd501fe238c0758ee301c2013c1fc83fd00d6039452ac10d14aa364c07a80791d79295607a8eb081c303ac52a80e101ca003c205823ca1cb043c07e8d8c9ffb0fe41fe851695670c945594fd5864a0e2455941ed871207b442f4cdd864a33725c0c02d088a2e0255dd26b1c09166e560876b15850746416859a81ff074419282e70d3e023c36a8ffd15764d9c07f93990062030c1d39267038a242c00a4abb83a2060408d811926ce2a76213902e83a33ff447181d1006a42d436a936704c240bc9ba91f521c9074619281d101851f5610594eb157519d6067926b1b01082e71694eb1b55074619282e70daa1b2c34d869f0d324d9c07f88e305b2061c1d3817b03020ecc988820b22661d8ca6c8fe5047e0b0c52587d51faa42346ff40ff83a2238c19282d901d650b433a8a9d22de4d9c173937529e203fc34c86d5074e082ca6c516fa85a45ba54ed42d01d6013433a81d1153a061c52a503f9b2e03f46f84a5581d63b8c83d4675a85a03ac7fe88e3044a40fc2ef868b0cea0134a6c94f114a953ce6c280771b5d53c619294f0a9b303848fa936694ab0c94471903f14aa0af4a168481074e217c0d18234a8eb06740ea503f844a0c94a41903ea5770fec20384dea07f50b416c92bb28ea17c49be81d523ee067481f5475a9b250b60759475030e53cc771942ca9e7466c9b3542d91c60ad41619475074e05ec1d9907b01d64c44072913308060ff4205871500d6013c3398109021a35f46fa8def1bee1d24a164ffd9ffa4d9aa71ca6d151e0d3c5574ffd9ffa0c9447190b50d32030c1d3885f03da538aa78cee329df061c06154e384aa4c72a6cd4d905912a76a718a9d1b2d538e07c81051d31538637086e30f5d41ae8358d6c83a316e49bf936711c653840e882c3263953262728556a7531b8c1c6885ea6eb0c94173869905b219d481f819d26e907469b393a92992538416481d1273230c2a70d4c9057a536450f8b26a9b30e2437281ef10bd53269b388e329914ea69b388e32752532615c82bf038208d2594cb29141d51d619280c2a89f36b46f480771b054ea6a3a9366a0f7042407a907aa4cf0c9416c82e70d323fe40ce938a99bb0b9c34f808e990b102462cc01304792ca62e08948964f2c9c5948c5891c7238c9b34625820e093c3958624957b36046d58abb80ee379a55bca63157a2afa471c325070e238c1da819f04aa4dd2559c85f14ab1a641734a4d949a31c40838c84949b043c0828cdc9497292c5268ab309ea2aea526c4f309de2ada525ca4d149613b452a4a379b9201e46be48e3864a0b9c34d869905b20e1c0c3817b030228dc12a881b045a09740e5917525c6217c36590771dc6067c05c82e121fe00ec0f98c1311c64ea43d791d1095e038c04392670131238e0f988e30b5a50029d4c5d30d1d28de1c3832505ce1a6c34c92e30daa067c16c8a370022340251bc17b03020c9417383870d32217c34d92e3146e038a9c7c72b021a2aba9bac32505ce1b549c54c0da6ee483c905428987a2165423b85b505123032884c4970a424422973c4891685461e8f2903910ca2b52884c10b082e4c32845c41d07954136303825d115a067c32186450b0a15f4a768711224e1adc258840c8153113400e8027007200ec6b780a926e94066831866e9f530a0c9d34f9583962e4a7c9c25b117e0ffc02847138e261d7a7c7c8d51c8d181634286049f13079414e4ef59f1235dc99088452072407c4328ef49f131044a529303108a407c77a8e4b2086388c7c0d4d91eef4a3c7084ef588224c947268533188a114c70883ef0866513c25d8e5302061c94711915f08b9205646a8e5284e720541394beb889a4062570c4d50e8108e630382388c0b2b8430287330afe1902570c6430c8a15fc2bc94c890a31c648d147eb9e7646bc80e41258a56127c09284371f52214444280010fd52b4e5698beb02c62b82569c17102ca2b4a5dacbb5067e2faa76fcedf1dea3c82511c419230e1312312c41b203a189442283f52211197632e816302da288a0a9c0a70a0e054a7b5d2e705992c9e7b58b250b762c9a7b5c5c10b7e315a77ac56b0ade3b8275bc5d9210d39560d880069ba7) (q (ReplayFast.packedGroup 6 0x17dc20a8c6f05ba03ac1a48d1325fe045c5138cc118ea02244628565009607543e485cb1a690d263f88c6f0e56532c45288af0f9e458c63a8111152e330211ac033046a343c3f886130d1e16e469186f50d5e1a8452c881d144e344c3a1872b0691289e0758d0f0fe217dc3098c6f05b2045c63a8269118a28962b28d30846b1bd401986af0d420b645138c6f0fe2184c34785b914b608d40d3881d04d2045c3a18ad106922bcc3d487ad03020b8c57c8af5091a28921a4cad1158e0d24587481d85b60b645758ae9067e0d2c5768ac7069108d63f88613046a18860128079197508d63f88613082a31bc2fb807f046a188403c8a5c8c43184c35786a1022e1d0c56882b1103a4294519862119f629962b2942e846b184c35786a105e60b7416d826b04e252ac11a840514ba045c12d874319f632840358ad10e5651945874a5d804a31aa52dc5b914b30b6c16c8aff14ba1ea41a48a5b06960d4452c4a5b85b60b64578836314b5289e0198d4d15b6351c2fb8a2714ca2aa457e8aff85b60b6457f8343242d2bfe16d82d914b20cfc52d4afd9a8e1abc35080eb15a21d0c08b8f5b18fd2aa6513839d19ad29965548a278dea289c5328ac78f521e6c5874a658dea2b6c019868f144e16e435786a105b60b641a48a5d161e1d0c26d8b0686931da417e82f305b60b643cb87a30f5a0ed45988b0515f62cbc591834925162994464817711b24e0c5634a2785fa0bcc57987a90f5a0ed416d82d9144e2bc457a8af906a2296424681811449289e1a5836316022c0c52d8181091a289a579c2db05b22bcc1a58afc95b71bd416d86851a86333492f8cc9115a09ac31a8cf715a20ac440e884118fe10748ec4ad185b60b648928aa985b60b641a2835715e11bd601986910c261fc46a88d0f05fa0bcc16d82d919920edc31a839f15e62bf41a58b0e82ab184c3f882dd05b207d40fe8cf702aa074a019c6f500664ab48dd8a3a94af4a1c645473ba55a4d1237ac0330cfa295a019c73b0d661a8417f82fd05e642ec2d980330c2649e4214867b207a1fc402886f5076e08a467b8d0f1aa2350c319839f03fa2c3458485bb161500ce6a38aa90e762b4456d80792402410c35986a10d6a32cc2c3846d0ad6275460090c900664d1c58d81fd19412b6e8218d391a861acc35086b505b60b642c3846d0ad647944238ba9179614641a5861e95a331bc66b8075255a32aa554d1bb15521cec34a4aa98e761a0c6878c6f20864ab468c8d1d0d661a8435a82d90b0e11b42b58ba923fa172a39dc6790cfe1a0446a873b043e50bc2ee85df15524b0451d4aa9843e1abc350873d22862aa46378cd71a1e01d46554aa9a28600fc17982fd076e1ad418082d920864bac44c8bfd02fa060c94f8a55155e2a541ab8a848e7719fc33c868115524ab439d4ab182ea013a39dc8d515621cec6a88079197d1cee6a386af0d422b6c6508cab18de410c39d8cb10e4a0bf417982d9076e2b4256dcd470d5e1a8403c807519ee335c821873b1a721c9417982dd05b60b648798dd915a30e7c1718b9c9563351c16e82db08ba328c6858cf11a1e010c21a801918de10548218d130e4a14e455883f521e609ac56880610fa6210480e4ad198de10d4090929f198203f4559d31309812ac631188a5273e1ff468a849924c23302554c68114af480451d450f8a1e0e6405987630d5a1212471ca5711c52a9e03b8d769543033c53b83bc953f1c6c8934a91a38a1632547c3fb0c8a163253ece6d1b0e01f47194a7b87120af41de4a7983be081a52bca57199e01fc66d4a7787160e247534a39842e28e2531c1af000d2986012933e94bf52347994a5780f601f46884a5380ee35d2527c20d28e9291e0958d54947319a401d48e398e231dc0408c828e07369c6f180771af903fe1fd84090c8d038603e807f00e6388a02ac1870f5a0ef2017c02f00aa08349b34055a0ee0c9452980e1064a03fc0178303076e1da41da817b030e238c9cc8055185e30ec5e88adb163e0d345b0929718664e5c46488d9270630fc3cb8c3880ab0c9407f802f06060ed40c3939901c2238c02a83511791015607088e3273201541a88bce80ab038419280ff005e0c0c1db83b502f6061c18588e327320b643818a470b8243fc173869f0daa28e4618879700a9291e35d876902f64e5446488d906a22b44523879717a629262798385270d291e1a88bcc8e070d4457f40e1864a03fc0178303076e1da41da818102f6061c471939901c2295c3818a8f14922a9c5568a5f0d764e5446488d927062ac43cb8aaa8e070c9407f802f06060ed40c083b727322abc3d18aaa81c316e49bf8a1f064a03fc0178303076a06049cc8a60805f1c0c2dc937f0e063f9c5238a4f19ba038407f8a630b720c94114802f006a0704484801494c71c0c7f38a47149e03849cc8a1f14c32ab452f85c115512946200936c9497205c13a4703a0ee3f9c5238a4f27321c0c0708ab31faa4ea407f88e3064a030c1d58a4a8e0729847f38a47149e0384559838b1faa4ea407f88e3030e33d41dd87690f5629ec1929399252e2aa41b88ac10d822afc5488a5115861c0c531803515411c0e38182d30db6077418e9395119220ac46c8821270e04a419b4a61a732238c0708fe7148e293ca714a57864a294e36582e6949f060408c4a479fd2291c21390d6948f) (ReplayFast.packedGroup 6 0x191433e86871c6216bc716859512be0d6c1b0834f1366262c4cf8aff870e408a57acaf515fe2bcc12c8e2e95ff0fec4b28af71c5e2bf61298af980a235ca57bc3c11c4a10241fd83c50c8a19f43438e311c5a16bc2ca8a0a95eb38cc71183bb073e26e2579c5ff04ae35ca578c845203e211c28c810d0e56130c30ec3f50c392bb636882e695d7022424c91e5107e21147fb87e3203e4c6a285c70d21f111fe285847e95d3078c327874c854b0e2c0ab420183ba0a941004add892e10f495e4adba30a0a0c7d4811103d6308a568c2b700d128e610b8a39158f400401f8a1f03a52aa61128a9784ae52ea532c7410e5630ca52ec0e320f5230e12c88c32035296ea76864494b31e4c3b04a57a13e388a519c29f146600947174a3380f23c22515c0791c5d289e8aa8d33297d288664f8d4f19a527f68eb81d8918b2ddc9c48c20805b00b42d683de903b14cc37ac4132629189e2b291dc8c2f189c74d8e930c2e3a3c8f386f48c4f184c30b8e8f1d26009403c8e0c8c2f3a4c0678e0d103a3a4c20889fd1d3208943138e8d019e383402192791d3615cc80e8847107e40e428c8865144208fc028804d084e03aca5d8e951d3a185c4624a2193fa3a64112918b1d22033c70686271d1a49e474d901d107e212c273859128ba3a743408f3b1d2e112481349fd9d26033c70680731b1249e474d86271d1a15b420a843500864764423883f20721464432845313fa08fc028804d084e03ac74a861725961ff24fece93019e38340398d8924f23a6c20a84350c4e3a348ec903910ca114c2dc83bf0ada517474e825724ee2d9c21386831d2a14e474f4627819e383474989fd1039030e31380c293fb40bc213811b2335231621992cd25ed22be2fb8e06911348344234871909a47fca49481d80e6362237ac07f1b1103ee20b9321108a407c07d807f1dda043c8c046b5804a038207dc4170a6603ec03f8e8f24f6038207dc0fb292d1ace021949c8d530cb43d586f68d430e5443843278d960c9a05ac0b51815193638990790c89014e303825f00a6191225dc3f507da147c25d45cb88ee0fd41f683f10a4e172c44484f70c9a4c9495583d48b970fb44339324899f133c010801f2455133e01c803b04263fe2180c4350866361217fc3b322b90bce268846685bb0b8c57b415586920b7416d815504ae20720aac34922b6351c2ff82ff06922e548ad8c8b044a0bcc6a38c7f00661acc35082d90b1a31cc2b98155177206b459242ff85e60d248ad8d470c9600cc35986a10b7215ac17f858b0d52315c2ca84cf217631e2179c2f31a8e456c1a442f3869246ec17983491a9a31bc5ca92610bfe341c6638c95208644fc6ae42f385e622bc6a68d650fe217fc64a9043230e3572179c2f318de42ec69542ff869245f410b934685e70d2417991bb19d50bce1a482f323763592179cc6f0dea172c09386b506020f442428349019e0bf40ab88af06921acc35082ff05fa0bcc1808c9523a649e423b858d1a0e27f42b98adc915f46ec1a446f598de01bc2e5c349019e32aa1a4c5cb19e20b6c7c983488b970d240d386b30d42333468e858d0ae6172c6378d0e8b97069c35086b505b2410c23685cb17510d2668783490fe11abe0bf8066806700cc11f8cc90d5e00cc11f802519c91abe8ad80330d5e08fc16e82db10391abe01986af0dea351a40ed35f24ed1bd6129824f18e51abe019823f229918863f88d2a81e716f472a4033806603cc3108c7f04ae00cc3108c7f05ba0b6c902462181e6456c267c5ff1a8d0556a2e87f08067055401987f10bee105407985ff14ae1a2ca548c9882ab03cc3f884150066474c0aa868b28ba52a4684415598de410c3f885f702aa001ca4f8d5682ab518c3f84033806635343f88c6f01e62e546838b8d192a410c8e78d5c829f1dac4dd4123902223449ca40f380661a8417f82fd0d6a0b6409181551a9a343c079829d195628ec138807519ae410c0a7821f19ee11b41718b72829f0bfc179868f207a08a2079c12300660bfc17984cf006605546a681230d5e0bf4956821f0d0a33dc3b080f3199a31fa079cd51003a4ab4687807b083a335c9178b691a7e330c079804b0f96053c80f94df1a71133e3478c8f045108d62ca89c482ab00cc09187f10c261a3c3f88155046a0d2651d8613255908d63f885f7043e184c63790430692009411a434999e2527c6894235843e08d20aacd230fe2184c310412380660d2409187f10c2618840aa87f1046a2994a2a42358fe2517403c8ca082ab1fc4309802482470d2411a80330d5e1a8417e82f30d6a05540918cab255a1a146a884cf1a7211b41db873f073e1ca45f144cf806608d41a48155024632ac956929119ee1a1417e86af0ec235340a7cd5105fa0bcc16c83b7073e0b8c4bf8b9f1ace1d2469f412380660d246a682ff05fa015c14e84cf1a7209c402b82fd05e60c0437a90432256335c0618cc3029e02f40918a208deb015c51d44cf85fe0bf40198057053a35341a48271046a055435086b505b212d4267929108da33dc59a8b730c6606c45bc44cf9a8e17dc51585650ae650bc67b41558d1e05546a143498066343c3f886131a461abc35086b50692133c689874308da4e3a267c7f10bee31bc82190d1198203d43f8861305b231d446285651eb61c7488684ce869300cc68787f11a46)))) (q (q (ReplayFast.packedGroup 6 0x379c4608e030866106425e83f508b1195629c94d288b3379c2a588c11c06195422c847907ce4d6232ac5150e8e19523e9d4bf108a407c0868419092e12f42908de689bb2af42c084dd193a1f4c4208b0e993b044c2c08c8d0afa161464590b1115a414419d826b05be038c3f481211b024c9c42c8dda89bb325439886ad0b02365ca0380f5191a15f42c28c8b2162109455e8de7260620fc7fb9153093e37e42a484dc992b15f42c28581033e0ccca724b0fa606379a55ec5811b56379c58785811579323e2be85850b020ccc6ad42df85be02349a44c7985ee0b9c9a54c758832125c291930a98e710c4a514c6b88324c2a5f9c41917e52f260808bc898af07bc832866c98ab10648c44c3fa4d6393a611c58b04c6161a0f8c02303e216ca610c0e7001e08f2605c6070c7d2f4e8528879082a14e4392948922f52f4678681111bd92f3e31a879b0e8110e621c914e8d430cbc350473d8e161b143c3873c979b136c8cf4bcb86520b148504bc9821204346d34bb98e221d0a5cfceeb0a663ba25cacdb11b4a529c6d74b8d8da63d5a5bcc9790ef225da5bbc21b007e400419281d296e751241044855803e3a82421c84310a92bee18e831515f52086050837710412dc626d904496d31af43764b5985520dd41d24b3586520afc1db4b318302448a597c329057e0ed2493d397119e203410448e9924e24bc24588e8964b02849954b2386420eda58dc5df07cd07be33681ef0ce52c5e2c486830fe92c3e04080cf1b9914f629e94d2961b0d2c5334b0b847e08da435c8a510d6235a584c40317d51a860f286a0911322241e74b078ad651aa57ed2290d0a2bf2582c04916e12c0e3b387b295fb3da49594af983fa3312579cc5318aa1de45f649fd8cfa4b720abc2f905ea055a2d4c1832719100e25284030b510c9e29993fe84cf096c0cf89fd044d035606a8e2f07f6099c71f8af315f1099e1fd8e2304ce35cc02883271c460354717814f00264074423851924ea38c45818afd07692c0e1c3838921e52bf60a7800d21512bde1da9123214d2bd61c388eb871208f206ac2651ae6053c71380d50aca2bd447580ff058601fc71148eb95ea15941328d73029e004c64f8c9d0c0a18d41dd82c506d207544754af58aca09946b9814f08120fec64f8c9d0c8618fc30283bb06d2098c475c56f1c41035671382651ae6107420483fb078a100464f8c9d079621243e788eb01aa190c8f4823f25ae012a06ac2651ae60f0471283c501c249ac343867d1c6216bc06a48eb84ca35cc20e83cb2072219442387bf07823894713842f15ea23ac319845301c249ac57b86890cfa38cc718877721f92bd61e08e25085e09946b9841d078a0f0c64f8c9d0c0a1b3471986b70e624b3c71448eb84ca35cc713814f08120fec00683c10c8a01fc7118369057e00ec315c5b907cd099612f9360829f389c4758e2304ca18ac20883cb207221940a783c11c4a0f140098afd04b247bc8018c491c6249e46b983690b7216546658af513f52bf61fd8e3f24ee35ca475c2650c563884208814f07f601fc6b982af055a0144996825f1c5e0d5ca3f42658c5638840a785730ade38bc71682650d0a1a1c719839f1c4509963158e210ae638bc2b78565029e10241fd8c9f193a190c31f86051c660e7c711836904ca35ca316c00d007518ae315862d1c46096c1338d728c5b098c1308e3f1ae518ae3158565029e4d846b9841d079640e443288eb0c5a388c7138e3f059e2bd61e08e25085e1a2431784531c661dec57b48eb8aca10741e588490f9e073c10b8e23048e255c4a8804b006a0244475462d848e0abc499462b829e18ac6b9825b26c118ae009862b047e091c9c58e228c5718ac57a840907f6004c3168263240e076257ac40907f6327c64e862b15ea469c711839f1c6618149f64af5993a327c7168af504c618b6711862d073e38ca57ac40907f60f1400983c3078225740ea92230c8e421c840895f0b76258a316cc9f193a181412e80fe8c5738fc316426780fe389a0a7c62b1ae6053c717826715e618b60708e268c57053c13389a9136a18ac4d8825b26b918ae0a78e2f04ce15cc193c25b1c41099e0a78e2f07f62bf44aa414f8812101c1fd80130802327c64e862d12aa053c71182471ae6099c12086051c42413411d862f0c561c4483381d8829f18b420483fb064e49b40a743278c5a10241fd83c500260f0c64f8c9d064e38b434386430afe4b4c35b43278c5a004c80185b9078238941e283271c6118b61e08e25078a18b40a78b031c622c1457a43278b5e0c9a582c685136918b620383fb0786100464f8c9d0c5a26ac36784669607053c33d89b4960308b438d46058e5a1ccc8934267829e099c710825f029e10241fd864512aa1a241208e2284cf0f0471283fb0786327c64e82670c0a2d647168f43064e38c257ac5af1c5a0c9e2ca89b2829f2bd40a783271c661c9c71782e304ba3882193c14f047e38cc5808e23073e0eec57a87271c5e00344bf8327132a0d4412f8d73083a012c3e4903904ba38849b391d91c5a4dbc4da43279c662c04711839f029e08fc57a87271c5e0cd412f8d73083a04249bd414f9c662c04711839f07762bd43948e2912aa091c1b28361069e35cc483897f132a04541938bf5029e26da580ce3315ea1c9c71783c11c4a10241fd83c504b2) (ReplayFast.packedGroup 6 0x58c02d814e9d3f04ec20383fb078624642728779122e3a76364846a9d37283c509876b14213a663b88a0e9d2f1b3c1e1846a9983004c3668cc09d2b003401b4e938026400a748c38929813a3e1c482369d1b0fec0288e5585860eea719c04f022238365fa823c9c0f141c8314dd98812004c11d4d9785860af411b4d1d878a0f0468e4d8993fe186c5084b29965227fa6b2c1f5189300341e094008d5f060401b442d885a1abc4fc876b13ed1abe3b88777143110b650a8a170eda27d2176c00d08021aba104c2ab12a9080e1e283c10cc231220d7c20905da080a0d6c42d035a06bc4c44d619ac228643ba89f69ac31dec3b789f89a6b34d450a877d13ed357e4a1877512924b7c4a74d5d85e627626adc9a3067e263a6abc5ed13510bce36782f29aab285c3b78a149aa3176c4e34d4d8732414a6a1c13b137226dc3b58777137629c44d74d3f88120fec2f585e50c7d34d63bc877b13e934ae38890669a470e1c11e4d1d8cbe16ba68cc2f7206d3456281847c9a271b8c38591269a1f26dc2dd89b09a17272c1ab898094a32eec83e8a5099f733ec4e14d099392272c3b589cc96f32de44b44cf599ea2532683c3c500264184681c6c70b1533ee2dd89c899ef004c45e8cb903a533c66788a0a99eb24ec3bc894a99e328243bc89b299d726a44e48779139533965088a0f0ef226d2669c00d08020ad40344ccd999a27ca667c407002205d4a074ccd94221ddc5074ccb930e1dd44c94cc794261dbc5084cc59392121c4df4cc3997e37b22dbc00d00710aee203840126f2146a132c1e70b6d04ee132813b197e0aea660c6d103ad2b46006840115a132fe65f8a7d019e1174040807f1b6132fe03980771b610aee132813b1bda3c3403d806f08ba033c53e426587f6014412b82bb04ca04ec786845d004a01d47364cbba4f20eea659c2e32659328e36b82ea97a325fc1a589949577134c23442bb85762f421a7c34f06820d144b2434f92aa0d3c4dc495d8fd225541a3897e8fd30d0419f89508577099414f813b0102009403c80d4843300140da413b827611741fd9277078225746f082191c0a0aec208813b08ba004c0069401019e085c6c38dc3003215bc8ec91ad0fd2382c1df89ff0582400a4aec219057604ec22e800d07822574a0080cf157607d410b807308223a2c7308cc51c89257610c813b02aa117400690e11c7e1004204867d260a0f1400683c1280246dc8438ca285670acc33847e98276117410c8e050782378441f884b12ba382c33e87e892bb4d944ae47e9827611743f4895d819e361a3f4c83f10960f046f08c9b0432381409d815508ba1024006840126ca139c70585910ce250048db87e884330aec208813b08ba10241fd800d00220f042dc8cb306d2086493c91a71b0e37846e183c9107e211442587e3044a00dc79d80b926ce37fc17180991306022423493371b39086610c9043027611743a083fb205e013c821800d2276089423482e5006e27744c1818106ae26aa10cc5b90276117415d8cb306d20554204800d08020f046c38c9b1bc2382410c823f2276089401b80bf260620fc42584e70b222574a2a8e0b0d02416c338495d80260f0c2b285730ae2370c0eb94c31162276c49f831d16e5086610c85b90276117465983691c12004c1e182252716370c2b9895d128a06b44ea88b11311086609d845d078a003410c82250b1a00dc01d86d30d8e4d74167818719290866006913b0432160c17393de996704ec681845c994719c43f4c2b319950aee09d845d194637b41e083c305761fa434d846b137a0f9c587c5b924d51fa620e87e902122d042048013161d1fa61e08f9f00221fa499b8e6d1f8232c600c94d0857704ec22e8ca31bda17fc7e581551f7232c48468d5308120fec00983c3080208fc1268f4922925214826833b05764d240ea4cb19f72328c6f6810b023a11a44854ca382762f4622e83fb24ed04ee0ad83fb196204ec6f69043009e3ee45e88c8d993a3b1a09dccb10276347c6ff922f00f2361a09dcc8d07f600342009043009e328c6af8d6100f239dc9498067027605d497d4ca387f6013c088904323ca40e44328c9d15aa01e4768922f194532c603f800d080201c4736930700ce4ad476381211f82127c9dd4c9980e239b2646ccb107820034a0083fb196632340fa800d08020f042088079197e326c6f08c991b0e019c6b7813b24e232ec2b788a30b2a442c7054cbf853e0fec821926f2182328a659c3fb1f8e3814208904324de013c7ec8cb31da532366f6904324de013c7dc8ec701d6323265dc3fb1b86410c937804f1ea63aac659c0eb15d532c6658800d00fe01c48858e6c996301fc14f869307820f142d78f9f1f8e49a47e64ca39cee327470f4ca18bee52348714c9d81ea323264ac9d3169a276a646c41915d5322e0069372969b0f0c1e0848d090e23c45a689ce961f08fc8d1408b883a022a483c907132a0d444dc4abd80465332381cde31b4e1c0c04080cf1b91289e9e893249183364407b8de28fa7093c00344dd82124d6a25ec4a9226111662c0856509ba37c425e8d9708b212c619d88ac88b316042b284dd1be212f46cb8c8d19164d242588458897b501c51344598b02323464593490aca13746f894bf108a407c42388b9157a414464a826b0fa637e409c810d0832379c32a8e050a66)) (q (ReplayFast.packedGroup 6 0x17443bc8a13074e028419682730c922962139c4091d260ad462c85d10ef2284c2038013001a00445fa906324fe04e480180e3057e1aba050c0a1027609cc6668e9b030a419c5fa891506a22682139c2730ef20286139813b0bba1ddc36d85d101e60f140068ce5137626bc13d88ef063e0bb44ca82d30142350c0bc83990a0e42a432586650cbe1a0433e90e120ce056434d8b7919e2161c04f837b03c626c4178889b25d9028607985dd02761ddc4d7827b11de0bb44ca8ce504e62484050865b069d02861be80a105a60c7c672829f0db60bc44068311069f24ec160834e86230c7c375820685db174407989bb20c6140c188427b827617743bb80f3135e17444dd818320ce2fd413c4273827617743bb815b0ba203cc1398ce5137626bc176871720c649fc70393f109d2140c325865f12422de44d68cf10702028c0f1805b02621fcc40b827a85db03cc139813b0bba1ddc4d78279030623bc09d877701e626bc2e882ed13750c4624589ac85db122c769427981e6241a139c13b0bba1ddc0068401062209cc13c842d199a243c1c6817700ce321433282a39a320a7213cc6db0ba205fc0c2818711f6246c48a890511ce0df43a682ed05a60c7c050864b0cbe2404489805b03c62c9413c889d05460a9c97688ff11fa24442f08633039a0efa139c5d1080e00443bd827302fe06140718bf5123509ce36d813b085a33344c3890f0e2e49fc1688315030205dc9f8865f11e624a4528897113e202844a1805b0702078c1538272862304ec2ee87770ba203ac3b58387062210b4287881a86231b6c0bf8187062208b40c386db02fe0c443fb81870ef60bb44c6809111e91fde1b289668ef70e1c591431181d6004420380e30812004c11b838716460edc59a8bf50622253c4c9893111f225ec0ee82a705a2028402d838104e51dae2e88351134e0e34591836312f91d360c3800d27250bb61c682ed030e0034332829d03ca00da287c3c102f6143c479848b13c517762e880f3136e285c1c685dd06420edc07989b70bba0c8416c85d1142e0e34371813b0e9a06140c08ccd058a45da3a6c0f3136e174450b813b122e1de4666906717ea0d444d145dd81e626dc09d898f0bba20240c28ccd05860d844b145dd827603cc4db85d1142e263c40c8ccd001a177483e80368bbb03cc4db85d1142e0e343fb45d181e604ec3a385d1085a3a6c2ee876b136e1d344c7877b10330614404c363122d1dee1dd87798812004c6cb474d8ba203cc09d85dd0ed626dc3a38e9b085a102400983210e9a29ec57f823c8e9b0c8409d876b0812004c0c2891706a2268c1c38d97076d17762ee89dc8d9310242038307070e2a7a2eec5dd0c170f0c45845dd8ba204ec3a38e9b0bba182c2f68d088c1704ec2e88747148234222eecc49129a174450a89910d7e0c5407989b902761d1c74d85b90bba280c0d88d090ba6282c2ac92f3100e202444a888d15d222dc2bb89790c96184c15e86908bbb174409d87471d36177c68445d18bba17444ec45dd840240d42e889bc840303cc097c9b51eae26a2079c13b01e61d1c3b78d55198e3d5c4e540f3873604ec0978a1901e6339450a85dd140608042dc85bb1a3a33c2100c12f143204ec079839b142a0c6c2ee8a0319d633941e183c10d9219943058b79113a20441f389dd0bda22c467a899103620802364c12f14320f0c93f89a513ba22c419f89908c17339432586650cbe2de467881e30e9917761cd80f30bba182a2e4c5c91a39196e67281df03ba33c41018b788c1733ac09d45dd81e604ec1cd8ce507822c6a079c12f01e6177450840f3825e03cc50845d187863a72079c12f01e617a44e540f3825e28642e88a0b117a272c32d89911406004c4a681d701e517462e88d1c88cf17a49d1412f82761dec305812f1ac23f349f88717068a266a097c35d025e119c5258f571379182e1ae812f02761b243bc84670c16331c7ab89cc8c1729c44de840119163d5c2eb860a8ef304ec3bd87788d9304bc09d877b0d921de66b08fcd272220643bc89ef0bbb24f42ee481982763f342f489c08ef315944a18013117a34740eb898701e627c2364c7791a69119e1e186c910323a7c23345dd997217746834d35825e292e8fb8ea08ef30d740978f57121204bc7ab877900d924f6319900090330f0c2698eaa80db0034200806d073625ac0a789228ef304bc7ab800d27790dde1e283c1138a422449e4097812e2062097c13b0ef20e6c006840119ca34d46aa90c9125e0ddc1a289a30e2e418c1c993f109d2140c3b08b7900da27ac325865f014633c40f18063018a43440ad812f0fe60aa452550d18736053a864c13b1aaa34d43bc8e07068a268a0a9c39902fa054a854c3992739427e36b846ca0db3e7c4da4fcd94221dec4f94be59f9a2f92833c4070022039c70380e29aab35543bc87731431416e36783c308cd414e01989b4a09b1b3c2355037878a3482811d48120030f1436385dd0b0d3fa609d84d50da241b47e64fe793e61df45074fd5872608f27e6cfcd13f21dcc4fa4fcd8efa1dd450b4fc192861dd44a74f9f94261dd44f94f5b8eea269a750c35713192ad61e284d51d422ad44f7877d14013a8675089ef0eea1cf45024f5787823bd62f483e69da726b468ac3c307823452768c5e914213aae36484669d430f14363858c829f) (q (ReplayFast.packedGroup 6 0x17b42dc809f139627240ee831b0dda23443e0831702e205a44e08909157626f218bc31b062e2d641b88f8912d518b619f899e862f0c6c1d2883711961bb435d86bd14050c4e83883a4818f17b44e5409f818e027c188c2c10812004c3ac40f381e601544dc42d380aa174450c42b3940626c41ab8988818f0f041e2809f018e16e4843840907f610045038311141e07cc31f89ff0ad615bc10b80cf1e7a38fc2ca8dbf1ec20acc02841f388120fec1e281f30d8e0734169431187820f1404f80c70b72421c50385bb13fe085c2c586d313b10b4e3228586818f027c112840907f6031c31f83110626095c1694313813e031c4ff821729190c46063840907f618fc02882d305df36244b042d39c020ad60678e3e84171f541058e6700fa3602063c09f05a60ad40e680c6856b10241fd864505690b4e112809e856b085c1df41dd878a1ae436086bb0b1a280204fce95013e015418b83b305a6312434585b90ed20a7c203840126f20bbc37087ab0f2614440aa8311054a18b44fc89e312520e1427a938711ba202c02a87ab053e06bc0d3937d130e0c4c1b0820712b6077415a89708c5b18b449642a5814e0a92316c16501aa016c1b483fb13d225d427782b500a236a2177c09f00aa312434582ef26f227cc4f48487141d0bbe9bc831705a6027c02a8c490d1616e43b4829f0f32033c5078a130c5a0c7435d93950dfe029c46488cf1526236440684e9040e0bbc36e462d80aa1da44f48a0f142624b435d93950dfe0e1427a94b31191172637786b686f70d5c1a2897c862f027c02a8c490d160b3416985b90ed20a7c1e283c106f61ec463189b5141e281c18b86bb272a077c83a437b853e027c02a8c490d160b3c166837b0f221b840aa83c507861bbc35b8409080e2c021bdc3c5013e015462486ef07861a2c3da90570b920f1404f805518921bbc1e19057132a00341a5837b12fd172602a86ef001a0d141ab897d06f74df485a90da85a7312404f80550d16252215ec93706ae24ea0f9c3c51a05031e12c83be813f0f141e0894d03e6280c15e82d3013e001c2de8a0b142216bc34180c6813f0b4c0f98a03013e28544a681b126fe2642169c09f142a3b4431642bda2b207ce04f8a1508120fec1e286c703e60af4611858724da33da15ec1f3013e285400685e31ff507ce04f8a150d8e0f14006858b0bc600ea04fc94d0cca027c0f9897903ba28443b4829f078a0f0434186890d164d4c2c383bf14161ae40d385bf20d64e520f9c09f0cca004c5088689056e1a2c81b81d3077d027e33286e9078a0f0c09d80f30ba226e450c838d013e0af415a8ccd12ca07cc9ef86d52366415c48c834d134907ce20483c5151e1b4c4ee409f81e626e42e88a19071a1b8c332894d063a1b6c14f83c5002600344bc80c703ba49fc3b089a50d360b4c1bd8a1115220b0c2e481a727be07cc505885f0b7e027c7ff8d6c8ccb102400986650d5e031c2e88a1924fe08f2357c94d0cca25e40ee8a030b821aba332c94d0cca077c505820314211996501894d0dd2170433286af8ed24e5c467880d063a0a7c1034665940625341e28013078203cc2e889b914320af415a8c630be225940ea8a6285ab043416a4413871a1b22193c413064d0bfe34182fe8cb71cec0aa464986b62e2230dc03324a5182e05e93a48bbb1db452440a5814a3372287c7a515c111fe22f847e805b111401640558e3a015224ec2d91a01119e20c9182806300c4a36442d882a522a10ec41f0439066e36f819a877b1064986438b882a52a216ac41f05a90e0620f8ea486fb106c950434f87fe4a0a078c0f129690c562a38eba85e3107c6b542ed84aa4512168c25d24390b1620894a6840310f424e40d1848203420a9d17d236d031e02a80f31372031c02a8a1081ff0f141e08eb6818f0b14050c68118910156100813b05a2015421680a1062a0804050813b05a20154666842d17963a5202ac2010142031c0a9832b0aaa03fc16190a100aa0e2c15d40ff818e0804050815306560bb41e083e71d1a16e45508b1b0ba203fc1788315871a33fa178ca0512ce186c178933e82a7031c176800d07824dbc1f340c7862a1744509837d11ea34544f480a1069e276455d906702a624b448a83c508020f04067815f01aa185c02d80c712ea2684631902724fd0df618a85d114263454a2f434f84021744509838d01420ef4195848b11e90c561688a0e86230034200832b223d0bc61b4944e85db271c1688201014204ec3168bcb1a110b46100832d014217441dc838d070e47dc4c9834b134d06b60d68945126e06cc499427383ba077c4b94201840204ec07980a1136e1ddc4d782730aa909e6095861684e703cc09d89b70eee26bc139897f062a0b442e889bb0a06141c4d6892105da09e44ca42ed814603cc4db86db027633942e889bb078a0f0c38b905724fe4fc4325865f16f233c41c081e305e2226c97689b10da626aa13cc0f3027626dc3bb89af04f22aec4d54279866a09e215fc60b135509ce1e183c50ba203cc4dd82bf20ae47dc4db813b0eee26bc1398278857f03cc05091f7136e04ec3bb89af04e6101c1fd86d7299109ce07989ab0786134c84f412f9356119c4d440a184e603cc09780a084e702842e8827305fa0e341c386c9134e1b2c1a5899284e709cc050832d076d09ee1e18eaa84e7) (ReplayFast.packedGroup 6 0x51941da803900ce410c0c285ef0bce35a42348ae50f5e4c143a78f9c83c701b40f2809f065208a41c4831700aa031c204840707f60f0c00680110c7e191469f857f0bce00e435783b51662061c11680e7245241ec2359379121e4fac48641d1a6764cd418640d587f6031c20480d5039a1914028809f14c105b637086e30f61038e1fd805114c1035620480c707f618fc04f802526d64cfa036c0c71422031c0368a13018e01b420084090ce605b407181f301aa08d41fd863f05a61da404f86ff12ea281c4ff81e30c9e17442ac8f9111ba15ac0e840d5881210043398a1312ea10040068069013e281c32780d481c701b416980c708021024339816d0f62038c5088a130ed225d437f8a0703c6193c2e888dd105a283c97689fe82ff01dc77940e3818e284403680c70f5e027c07182fd08260e1c36a89a106962632071c76906520b5c4bd83b5080e0fec1e180110782152c2a6818502fe11f4027890101c6247c4b784f515310b5e20084090ce605b40068069140e283c50981e30dfe193c1c185d105ae237419e818702fe23d43de892c867b0ca41da41f38bca07ca036c06d002610247ea406d818e1024200806d0ce2079c1e283c11aa216ca036c06d23a232120bbc07500e23692036c31700aa01b43a8817684cb371c0378ee882ef031c04f83290812004c008823d00c60ed499b846913b103561fd80d51eea39ac03a807100b63c2c6f58177125903561fd82651ca6020403f80d51b0a013c82181111cea327470e426587f601e403b805b00e63bcc4968dd102ef05dc027416d878a0f04132406d818e01b44da40ff8dc6003400883c107ce121484b80350a0e140c05b406d86e2031c11a80ff062e015404f837700da05b447a8035138d01b6200800d00d20fec77480e11b42013c20483c5002610041e0823d0e2e474419e867100da079c2ed85b286ef10040068069029e031c11a809f0812004c3a983771de63ba40708da1046e44048f3823f1daa5174778437782d205c41bb848513810dde28388fb157624921b8c0c7046a03fc200800d00d2027c1e0896906ee3b9c0b1817109c60dc21bbc969018e08d407f831700aa027c25c837689c7247c2838970897325ac24287910a0625dc4b7848b006a23b2242c0c707821ee42f783e686ef1004006806907860f041b88eed08ee11f44b7437182da058c47693cb123d08d64ba82a9136903fe063831700aa1d1c200800d00d2027c1e183c1046a03fc28e87910a961534a01847d06ee121425c80731b960a3451b849706e112e66bb8e4d1c964c8424b847723da20fa242c40907f6004c719437787820f0c23e83fb1c8e3d9c0398dc5009e49bc0c181791d5a04ac47440ff813e031c200800d00d20c5c02a82350dc610241fd83c10f7203fc33883771c8e01cc6e2904324de2fd413d8999068a26aa1bbc0c700aa1ee407f8a07013e10241fd837703e618fc242859521963e42242ce4f00e63734821827b13b10dde0aa85ef099d08d602a8409078a004c1e184011c920ddc3dc80ff0ce23dd411a9057047908d61e08f630dde3dc41f3823486ef0f047b1801900aa0f0c28e854b0a9a11f47b78f6d08ee303425c837192de016c8d043179422031e18b80c713950c2e4d78971029e24a215dc8f1139e12244e940b3880e0f0c20083c108fa2264059851683970f0c1e080b3090905ee36186bb131d031e06383c107ce05ec1b8874700aa031c1e283c12112027c20383fb001a00440e582fb06161b8411487b300720aec27181cd00a2238c0be854d0306297448442bb9a36351404082bb02fa338a15dc7470786003420080670576248c7f289bf09ea3eec7c180791cf1072e01980c706e207d404f800d08020ddc0e5864b0c9e1a3c4b581e50b6e1a848038067053a1ae61c788ac8397003401c837102f6027c1e283c12112031c4d4874708120fec0068401065e1ae40e580690cee25ac7298f7500b601dc03989231de62ac46e841cb865e3e9c1ab898103960d6c4ab46b9855a0aa44ab896b1f4e072c685417b862e015435c838906521eb40bd46b9862e003404f80c706e21d1c1948039078a0f0484481f50812100433b868f0d72401c02a87ad0f521bfc3b4803306ee27244b581e30c9e174446e882d25da270c0bd858508251ae618b832900aa1eb4181817a89c733ec4e2417b813e003401c86af080e0fec00883b5166205ec48484e314b91abe1fd8b31009d174632792ee86e3031c1e0837107ce27321b8c0c707820f9c02a87950f1e003401c83c1138226f48478cc4862f031c52041dd83ba05b40b789ae83bb23bc0b888f2818f077406380550cfe0dc41c385ed0652027c2e88f89062e0154342800d0d5e3fec13446af870e0ed41fd800d0d72013a2e8c1dd06e20e1c1948033013e0034200806900ce07941da91c9026a1a8c97143718bda272c2f681dd1bb20dc4342809f0ba2265c006835106961abc35cc18100711abe1fd804f1206072c13445d183ba0ca404f8409002623ac1da437183ba01542e8907d14310c5e20480131616255a0eec09f01e61a1433f81dd0812004c012924883bb17b400684011aae0774034822d062e272a0eec1dd1aae027c15483708ccb28545b48a0286e303cc33f85ed139625ac0f2829d071e0c5e1a2899683bb355c10f80f30cfe1a143b485e10bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b40d8805502db1e8c0e5406d80aa0794102829f02aa05b415e822900da0ee215ec40907f60f1420083071df6047a0b6c1b100aa0af40b683a9071a1d0426d89de857b08a4036416d8362079402a83c307721e340b689de836301541e1816d00aa0af40d8813a857b0154159c7a313b109ee440823a845309ec28e81e500aa07cc114840900263a3c67f427b83ca015413d81f313b109ee3d18e548397284c3c681ca840b14740f2805503e60814114c79f1929081674689d883cb079402a41f38d9e05e20f2c1850786403c64a816d8d9e05b20e5c9d914261c2c5e641b18ee2403c4ed4179878605b626d846c824701543d2818509aa143c65d811e81e7403c02a40d5839613cc48e409f8c0a027c063cac9194a31dc0398d10813f10240098401260e468a036c3291d290156036800d007601541e08ef500aa01b4006803b07822c6c091806d00260f0c500809f03ca075a04fc16d0ab201b4091894b0b7a03cc360800d006e4de44f586df00aa00ec0638205013e0f0c06a81790362263c0f2c8b113b505e61e08f33035e3ca4677881108ea1c8434b40d580da048c4a58055001a00ec0638205006e027c15582a7055e258c4bb89b701aa09a20b6c12300aa01b4006803b018e0acc102809f0026251c50487a902f217a44d989fb26fe0abc0b681d714bd048e02a806d001a00ec06382b3006e4de407987690d7607940f98229024609ea159c3c10ba60f9a091c31d03be16fc091820684f727c424389e684530794036800d006e4de411441f383ca01b4006803726f207cc114c941090e250a102c3c10d0a0f9a0f9c2af063a079407986bb018e1da4036800d006e00ec02a82290b72174c2ef9395119e203415581f313e227bc97981b1034e4d9c4c341f3818e1da407986bb045216e49ca88cf101a01b4006803b00aa177c2e98037063a0a9c0f981df04f608120f9c0f3018e07cc4b9427ba6f20f0c2438b4d13ca22c40d8898484e7121c4d641e581e61aec036800d018e1da401d805507821eb43ca8b1b07ce16e42e981e504e60c749ca88cf101a0abc4d889b325e606c415f897e84e703cc03682b31275079607986bb018e1da403681e5128e24ec4a7894506361bb4464889515d20d6c13d41e581e61aec0638769063a4e54467880d040e077c13989b3068a0d6c4cf822d12bd03ce063876900da003401d80550782253407987a70f5a28544dc83e716360c7415785b90ba6079433240f380da003401b83c313ee4de44f68487142a3a744ee40c780da003401b809f01e60cac06341cb89d213b40e5894085670aa4156827b926a24cc1168345127107ce3b48055040626cc4af87970f52283450486bb272a232446c85dd125607cc925822d133d07ce27484ed0396279a0bdc32105c905b62b785731f1505a612d83be80ab01541e188b113b1038e4d581691215031e85682d280ab0154508898d0696031c15380e3134208b44ba40c780da252202ac06d013e003402a894d126e031c1b1834b02d9031e03681f300ab031c02a8a0e81ff009472940558452027c06380ff00aa28440bd85b9272a233c406831d00da0034103827b0b9a00ea13dc1df140d07964678a0b101a29e202ac76919ca333402a82d3071a34544f681e3091623da0f1c187200905b647e8939070e2cc401b40ff845216e4063806d013e10241fd83c5002600341e0863f03ae17c40f1827b03ca44343b4816d1e660af401b80ff05650af604f806d251e3cb4395894d1322285457d86bf16e505b620483fb0c7e027c03681e302da4432159c7b118c6383213dc09f00da078c20483fb0c7e013c88641e38026075c20483fb0c7e078a114c3c100da0034a0041f3857a25320a7c977136e053c49741e5827603cc84c8ccc818f01b406381798d8e003401d80370bc6163a063c06d013e10241fd80130c7e075c063817904d2078e17781ad1e6505e604f80c702aa01b400981d708120fec31f86e1078a0f0c00683c1006e03fc9bc80f3056605b47998cf319de3ca44a4856b0ace52342b881af0dde201c79580250d6e38d437e80770f863b5423a904304f6273a0b6c09f00da003401b80ff056625240d8898c818f01b420483fb0c7e027c00680b7018e443401b80ff87f6013c20480131662035469140c780da004c0eb840907f618fc02882ef035a3d1403f8dbe816f252415789b480db031c0368317016e03fc4c6834b02a308b44d040ff816e0c5c06380e392c20d844c640d587121aba05bc0b7018e2b9420483c505de073c36a8a8e816f027c18b80c708120fec05b863f03e6078c07f806d00aa1ec40b680d5072e0154006840101c64f6c3a785e71f123fcc03340ff85b20b6c0a840e3878600341e0908507ce103a05bc0d500da079404f80e3016e08a2071c1e301aa0c5c036809f07f60c8c0a8822d00a207444aa835712a102de6a381e301aa0c5c036809f01c608b407f80b726fa05461bd8bd0816f1004006806700da079404f80d5018e0c5c02a81e302da1ec41cb830f1f121d4c00883c3001a0f0423e80b7006a4d9c1bd89a881ff027c03680d501c6351c063831700aa078c0b6800d072a3fcc2f787b10f7203fc1fd8269009e05e42a88115004a05420f1c0d5062e015403681e5018e027c20483fb078a0f0c006840106520e2411481e31a8e298402780510d5e) (ReplayFast.packedGroup 6 0xfec04f81b3009d027e04f805501e606b40e786c503a206c409d41d183ea01b402a876917ca4b7c83982c6839f06b40fa80f30066027c0368055001a344c0d8813b17ca4274036813b0de62f920d8c68b1ac906b60798033013e01b402a800d078206b4689831112763f0409d868b280106b602a86cf01e6027c188893e82db01b44d7803300aa0f141e18d1313f20de40b686b70e2205e619f899a82db26bc14f83c50dca1b840b589f113ea04ec18d86890d160e942c3883713de232c0f140f380da26d404f80f3053e0554062813b00da02dc02a8faf0e2205b482d899882db027c079829f02aa031409d806d00aa1edc362834302f224520afc0b320b60aea079c055013e0a7c0aa80c5027602dc385904513b10316036805520da07940b640b780da0154a378604813f01b404f89b500aa031403680b70276027ca3781ad0c36181413489a100da02dc09d809f28de0154302815f01e61c444408bb91f5e06446608393041a3fe20a8c06d02a208d20d6c09f067e06b402a86d1131906b604f805501e605e60bc89d881ab42347b640c580da02dc09d809f28de01542048013040a055430280c50da20a92062c09f12c20d4c4c6409f816e04ec0af80f300aa0f141e0879b0f12027c06280d5211206b40d841b383e632520d8c05503e625641a98982835b056c03680550da242dc5c981790322073c44081b1035a06cc4d1899d133e0c6c18981e283670d044ac41b186f20dcc4d341ad855a256206ac0c500aa057c079806d0812004c06a90b704f6064206ac0c500aa0f1400981d3036206b436680d4836302dc06281b10026074c09d805503661ccc4ac933b041207420d9c0b70276015400683c103662ee43429400836703cc0af800d199e00da06ac62f0b19031602a83c5001a18d413481b300aa03cc31a8269034e027c05b813b0f121e6c0af815b0812004c0628cc117721d0c11e86fd040605e406a8a011412285c4a581df0b7a0de4157870e81ab0c6c15989d5057a233c06a880d141a4bcc4a742bda72e078c4a340d586f2232446888d90f821b741d282af01a90ace18d894313de17041578926818b015404f80b702761e243cd83c5078242247ca80c513ea27e44f7898713e20c6c2dd81e311920cfc44a899b15d208b44b840c580aa3e541e283c1211203cc31a8269034e08fc04f80b702761e243cd80c50e22411464a40c59ab603144c4833f13390316062862d1315031635e831b0e3a16ec2ac81e31192233c46c88910aee106c06281f3133103161b9833f11ca264c383924b0e9613c427592c6813f02dc09d80550f121e6c079806d078a0f044db89bb013e18d413482b313620af48448f95136625fc687928b119222544158ae912d208b408e8995018a0dfc3838336857b01b44d881a7027601543cd89b70812004c660893b17720c749cb823d119e080c40692f313650ace02a83c5001a06ce3668333039a177c01d409f806602dc09d815f00aa06cc396809e836702dc09d81b300aa102400982a5977208ea0d9c06d12aa015400986cd0da21ccc4d8897f03b2074499d81b3041309246d940b780da015420480130ed202dc5f2816d20e60822114c409002601540368be502da082696f823682db3f9c4da40b78ed201b402a86c5016e420441d906c816f01543b4806d02da02dc1149073041105b602a86c502aa344c0b6420980da082449d416d80aa1b14036816b0ed20034152816d006d0a9636283c50786055435b87110ed23e7c152907326fa332c1a987e912a50a96840801320e64182114c2a9055e357c49a4205855a25820eec2491465057e08f80f380aa03cc36786c5192903ce114806d01e607740c98cd700aa344c0af88e701661224486415f840a01b407981dd0326335c02a8a4d078a0f0c0af4229840a01b407981dd0326335c02a83c50786243c526815f82be1ada102c0f3040a243c03681931791081609d806d01e6064c0ee8055045206c415286c504090a963ba8cd700aa344c4ef422980da015482d89aa840b1df44ed41e38d7a16ec376416d80da015409d816d17ca414c689416da14601520b5c6e10dc62f92079c055216e015482d890b00aa416c036898306aa26aa06ac0d5129d01b6204801315ea03cc02a800d00da1e940f190a7076d01b6079800d15ee03cc02a816713a601b44ef816b05660eda0b5c3b1065a04ec3b889da80db01b40b392bb121603cc02a800d0f1a4b6c40d92b5027229520b3ce9700a9057e20380110e221cbc073848081e7015407987a50f460ea41d9879f0f1a0fec036804f001a057c5978cd3006e27cc0b38e3f24d618ec5944167880e10041e089d914262454847816b0a2227a42768da882bf0a7c02a80f30f4a05541d9878d07f601b40278407001a10041e0816d121e274c4ad86cf009208a40b3815f11e608144944229878a0f0c638834d0d6e1c444cd416d853e015407987a302aa0ecc1fd806d009e05b448a4205a11e144480582a482db05ac0b6804912c105b620483c500260f0c0088c7113b21b3c35b91f929d903ce20480131b2e05b409d820501e63a644f94205853e055402a82050d9e344c50942058ef227620f2c6c51a2505b63bc816c83970f0c17941b1a0b601520b6c05502470f0c6ae406d824601b402a81f313a501b60f28055036201b40b683ba80db)) (q (ReplayFast.packedGroup 6 0x47c5e48da723ca211c41f8845100a212c3f1901f0136195400280011986403480b81b507b236ac2b281f50b221a142f8937d08d22a1217ed2d705e715bc177c24d24c90b6e06794b685b30afc6d342d78ea6072a169c07f01f703ec77542bfa88a4d8a10ac56f244907760708da100f235ca07dc0fb1b4102de0ee80b724f23bf415f8ed7205e466c130842701d6085477c42bf83ba02dc15f8f5d1df10afe0ee80b724f213e477e42afa56e114a152ccd109cd077605b81dd055e095c8b9927701d60ffc21382a5042e4b94a498a39229209ac17682cf0bbe085478a86531e210a9615780b724ee109c8b980eb082a0a9439591e5108a407c15dc53309890a9620a8edb05c6093c2b9901728ba06548c28f14842b10548f288450fc60a9410a42af816e3d7405b81dd24f2104400c8c6f1e26095c8b9927701d60fe48f2883f108a212c3f1901f09ce19542c88f27055e3c9415d93651dc23c8417688c68577339c171809d017246b479082250d1600dca0c82ce855f1a0c81341dd816e08f47ae8e2924f238bc20a8c6f04ae45cc93b83ff09f238847c9819f229209fc15740b7816e08f477380791c4902de006823d03ba01e415d82bf084e4a3c02780510c2e03ac11f808904b63b5480e945d107e3bcc7fb860d117602da15fcd9303ba01e4208872b23ca0434422901f173e131215ec24f28fd0aee03c91e71de10ace82a8a7883bb00342178e230822479c71781dd084e4a3c02780510c2e03ac11f808904b63884a1b945d203a15cc17185f51c62211c41f9039202e4b6428c8ff710962194001916f24ae10b427783d683bb479c6c98e231c5e104463781dd0e5651fc710917504b63e4c0cf805107fe413c1c782af8236003464f80db10aa005493891e50cd20a962b28af084f712641044273a926429484a423b90a208ea11ed29b218108d60068fab08522fac06c804e845f003421380510896128c11787f8845314644348ad4841314cc1de42078d0a4772102c4632691080e43d87e1013907ce3038a5a83d3125c29083bc83cf00346b341e597ea3ea20f1c00d03964a945fa41df996a369a0ebc4a3258507460068601089a109458491e8829304840a491910c2d073e1718db6839711243fa41b383ce173c83241b1801a230a0d6c40b0c4d05e6341866f162e11140f540f781ee2baa0b6c2e3259208820b5c0771c99059e0128e4c82bf12a49d64151801a49fc9529062829f003493f92f520c504ee68c8d68825f04bc09d807f00e20094713413b825e1ad4774412f80de01f403d92ad1c91048e6d28da100f24ab46b940f3801a0e5c0f440e3892e44da062c12b0a52468205bd2d91dd902ce0378e48814301cc723409f80e6393a036c2f91f41015629f85351e7d004e20d861480230e1427a9386801b027c008801300aa3d5c006879d0071004e0b389bd0022027c009805507820f9c006936f0b52174c2f685b9014204ec03689db127e275c48580e306361dcc15781df13be081c3c592df101e24944b687dd00b6042404140a180da004402a81cb1355027e0b389d88027015400887a10245004603680550022004c09d80a10f3626dc0368011002604ec02a809f0e5e1cd44d783c5078600cc35b86e704e5004e0368055014200cc0098be51a261b3c64a401381421da400940a1802201b44da401380da04bc008c09f00da0154204840707f60f141e1840101661da40b5839f02aa031477d8011009e137c3678d130d6e2f9438891f7210240041ac8151221900461e28409013e01b4059816b08020fec02a83a1073e055477d80c50ed200440289043002640bc15b8ad1156a03cc76f81510d022f946a6814e80270e841cf90c504b62ad42b98ed480230f14204809f00da02cc0b5840107f601541cf81551df603143b48013001a004405080b717ca4b7c034823d1102418c5fa9337029f053c3be830a816f0154009800d210240040eb90b726de22f2050c0a1078a102404f806d016605ac20083fb00aa0e7c0aa8efb0ed20f0c13480f304522574362873d0d6e332c388835312a502861e28409013e01b4059816b08020fec02a839f02aa3bec0628769002602dc079815117ca4b7c8a5805525be1024009823d014249fa0a8c3c50812027c03680b302d610041fd805507420e7c0aa8efb018a0f0c362873d0d6e332c388833f1eb605b2079d37d1fd102de1e28409013e01b4059816b08020fec02a839f02aa3bec0628769002602dc6608d1320462f9205bc0b3073e055418880c48167027c02a83c5078604ec39a872f0c361adc23586e11929027e02a809f05b21b4485b8d1302bd027e04f91e700da02dc02a83fb013e013c05989bb01e61c2c0bc40f38e161b148e640b38e8e01b405b89af016626b40798487136d03ce036805507f6027c0288bcf136902de02a83fb013e014402780f3130e06c409d80b702a22f3c0d6817996e232520a8c179036204ec05b805507f6027c027806d0e2222047d7892902c605420d8c05507f6027c028876920e627ca079c05507f6027c02880f30ed21dd43be9073142653a4507415180aa1e241fd809f00a2013c204833517ea08b40a881112202095c1718ed481e704ec05b81ad01e502de02a83fb013e014431a861b016d06b602a8711244e01541fd809f00a2013c5e781b281e701543a180550d8a) (q (ReplayFast.packedGroup 6 0x35c433582e301ea470c1e4448380fe52e471a4465a3ce11920e8cc7f03a235ea232c0b3232639246bd8379a82e38e2159d01f22be195422e40b3a70a12e48f380b284f70acc45b4265a1ca09ea059c0b300f201cc02b841107a201dc05b826506f228dc08691e5107e2114425901f1686195422e915f05190de605983d100e601e4300842506220a349f9930284cb02cc03c805700e618046c68c9d038a109418880b300e601e46c694331b9506ae0388db68167479c059414f9e5601d476c40b3897202cc06ac17704c902ce0a780570166304c0d5915f01aa371c0e28db71bda0f24086839f06f2211a0d5cc1300ae006452a81ab038a32746c841ab808601c42e8804b1e563db475787c50f92528404487e10355035603885d101a9053e02b80b30032053c0e28de5021a303222dc10d073e1ca488982a590620d620a7c0710ba23db46b18f6e8167015c51d814f02ee371c0598ee8829f0ca402b84251476031c00c843b0cf20f4430085cf0952044c2d492290266120c2ee86430c8a159436685790e621adc046846508b63d340a78121079a20fc3e8884b054a01822eec3d1090608fc9d78db705c63ad45d945cf8b9e08fc65b85d1018a37922e8c071049a3caa2e7c5cf275e37922e7d3af1b6e3644171808901ea3cec78d809a818b36446f6849f018917363a787ae8b833cec6f245b78a6e0ef22d4c42505d61b5c39c84e48b3f40540684279824e09e22c6ce670dd639b2059c1d1016515fe05a848289df050c3ae4393892e0ef42778b4286e30dc443f887b0e3a20143f08f1d0aca0e4a2bbc6670476077a181c3030e29158e1dc8d171dd115660868fb086070c0c8328c9285f741a4881415384c6085c0a9940105f648ca143c33b05bd07b681d83b328de075c41e923d027a1bc414393d70b4a07b2288c2630cfa18040a982170d321a8c98292af0e7e4f3a1e1c4250cf60f0a287cd7f191248b2285cd83192248b2283cd87193648b2281c2e1144913d607a8d7089e714fc6fb440584ba41444568a4f248d0fee3018b2083931534342820707f610140e444f1819e3612189c4250c0219f41418259240648244fe8cb70d9a07ac0d2831289db0ec437c431385063ea4189901889d7033c73a44e38cfa0a0c12c90031f520b2c0f583a70766409c33784490e2e1d8a26fc08901ea026a032c25900c912e614191e0895b3fe482c4281819e38f2034c0cf1c7501965b28ce10502002c0348065279e04d491844ab85c6042404e42939c9a0ca4729413f852604fc753449d8c261fc40e844878226206a242c10f29bd12060cf825b043e0754883858305ce31e417a829d0c22018c98e447d804a39ca237c19f20a222b406d8339002a11b6010829c88c704448cd415d87ea0572225c0251ca1104e3068310881f3df481e8f2c881b14ec05b44098d164aba203c0cf1ce1100e306828321b107ce0cf81f2880349e476643fb8e6e538457e43d985063ea45fa866e82bb1054299815c878b1caca44935083db1a0c7f8401f8016007c0f681d287131cac30e838883a311343008679260a07421e1c60123b50f060128e8087730e741d0845c8187030c01b43a594ee2cba1b9d2ad1c810c36224830d06e50e4e120816c87131cac87b416d820205b2189c44906260dca1bfc2e306fd0e0e171809c86ff02f404e437b8852181c8094379905e0d621bbc297046d0dce22493050956077a1b8c10719d24eaa1acc24105c61ca41b740b7816e02a46d18359019e01cc7124359816e02a46d1807f1dcd0d5612c8cb6801b003442a434d801a142a1a1c00d231902d600680b4818700340614341801a3aa219ec00d17d50cde006924c8667003424e4329801a4bd2018c00d00610c8e00692388637003488c4317801a4a92189c00d0e190c4600692d8861b0034256430b801a4882179c00d20210b6e006901a856b00342374273801a3faa0efc00d081906fe00681be802b003400a41238eb61c6a054c0a90bfe048a0dac23f297506c620a9410824702dc054812303624b940d881230c264ab46b98d9f203a093c41f884b09ce16440da902708923cec6d441b58d0651fc3938db08363048c30992ad1ae636bc0a68d9f036a06c412a927c836b085c6d594630ca608fc13582ed058d06c63458db10e4e17dc20a941304e6218a091c613024504be78f8f16815306c405b80a9025e0ad4972926b0b72085c067826300e638c4a5880170cd245442b2884d1082422a097c12f001a0b4c0ee807f1ace347c77640a9836202dc6d680a9016e06d49728dae836b033c6b98411036a41fc6d5887126c906d60678d731b4e479441f884b26ca4e146d540a9816e31c42178c6f03ba0b6c05481b503bd0b6e0ee842f03be10942088b951a3e1cdc6d4882324f604620efc4111b4e479464e90390c2e219493d81df08a506d68f983e6836306d405b841103620b6c935810905e506c66d6830b001a033c6b9841103620f2441f884b1e764bd46d441b1819e35cc2088b95079220fc4258f3b1b52128c0d8430b9b3e033c6b982e308222f246d391e51dca20fc4258b431792047c6cf82e308d22a14245937d155906d605b81b5297201fc76a41b59b5a00340ee8da1036a359c68f8da8860f4d3c57741d1801a19e4300842517d60744201869d0b3e3e8c2b141b59b3e0b8c1208411085e) (ReplayFast.packedGroup 6 0x12f40acc15906e10be609e802a8517347c6dd41598cfa0f0c2a68737076605643dc82f90d8e1be20acc67d0786153439b83b305161ee40ac86c70b1e45aa0f4c24d048e38d20f2c1e500e6120c0f48235a97238ea0f4d08d052e093472287292852043c58e41e583ca10440a888d5088a07a411a83131aea36e46c58dc3086a03f424c85390de90c4e1ec8d811aee35f46b881fd0a66090424c8312846b1044300867b075212e43a9866d0b2208d46ba8db91b1610d407e8499103908d611a8d811aee15bca29423589c601e411a43a988620ea428dc2bf1af90ea61d484e380f237221d4c49700f2439410441e988220ea48af85e703d20f66999843523b201e481c8dc908ba219496743a9984e10442f383a900f236ca1d4d33323b2211480f8079059637220f2c151075219f41ec84b9039609640f244b9953218121ecc4450c0219f498286130fe20a0c12c90031f521fd41648153052e003c0d1906311a63fe409c802a83d307a46dc43a9888a13a414b83718cfa09647d490630fe90c4e104930b207e0d8c3f741e9821a07a2165c10d26ed0a5e1d982938cfa0a0c12c82ca82a301ac0a880a084330b8c084821882a312e427140b3816634b2050c0a1226a3d8a050c0a11af201e46e240a180fe0282092c431086a396a059cc7b00e6329a035d19300d602cc1e88125207a05441b8867d04c6085c16482cf003e336c641806f195d007e10b801e82a30494035903d01660f4405b807700fa173c636867d04c6085c16482cf003f007ca58412580d60f4409283a902a202cc1e8829f02aa0c4a092c151084a01ac1e8864b016e020403b82970b9e0a4c947804f1c2203ac092429787a2184c3f8815101660c4a0a8c06b07a20a5c1d4829700d602cc93c820b05e605442888d7a85e70bcc6db415180d602cc1058c130cfa476441f884b09ce164414182591f52409c1ec866f05960fe49e7878d02a11446126941f0bdd143e12685ee8a0f47944228849203e1f3c283806f277e14f46f282d71bd9141e76c84dd1b490ea68f38370872711dc5d8437780ea3db21b8c0d50b9d0bce71c806f1db10a5e03583d1016e020403b807d052e01ac1e880b700fa01dc21780b30cfa49e410587031aea10448ec903910ca4b3c53e828304b2400c0bc82cb03d61e349e79026852f479c6bb428b85161d541d48f6a82a70a2c1d382ca80d701ac8f58153052e0bcc7248371066f091c9d742f3852e0dc4038806b05e6054c08483371d5e022419490511ede09ac7fa4371852e01ac81e8d7b05e6469419b8d9101ea02247fa83291bc90cde035903d05e6054c0598a3b018e0f4408984a90266414426683e7225d0bce0358511052e0cdc7318e4922220bca19bc2f300d6144414b80711eda40f4609810f066e11743948c9d23ca3abc63a883f108a3dbc425901f08922d0c26284710a3a33f219bc06b0a220a5c0388f6d021e01c400c843b00d632748f28eaf107e457c3e8884b1ede41441c993b685e701ac81e82971af614446e381c500d640f48d28c9d23ca04346c88847107e220c3e8884b264e2d0c090839308e237942248337095e457c8ef851b1bda14743a39370852f01ac8f58296856742bc6394297852e0acc0a9864b00e601fc68f829285670a5c035851100fe01cc725810f082e15e48f29109108a0acc726429785e601ac81e8079052e184c3f883710652143a1b8c4110c261fc41b88507288a31ca1b8c425078619ec39b8c8e85e70a5c0a9806b207a0bcc6c6806b207a35dca1983291b950bce035903d052e054c6bb8411084a18041798a271b95054e03580b307a2054a14bc06b207a144451b81d1885e0afa06fc089093e4d32035c371089a180414b80df221601ac005813506ee18dc0e8461581f217ba1acc39f06b1184608785ee86e302cc1e884e306e118168638def295a36520f4c41123ca211480f86551b86457c0f48dba8bdf15bca6d4371a3ce0dc22e8c80301350dc632580b306e217bc208842f0ba236046ba8d7703fa47642b78241108e20fc81c900d0f7e212c43280030b8e2d441eb45d18c9602cc1b885ef082210bc1e880791b6637348ec883f2072212c4328b4309ce16442e88a37051a1124967929508b917461e885d08bdf1044039807f1c9e38d48ec884920721f3c432856f082209345ab935b244a38440758e4b09520a4c9148c7308b9179e6c08d7504ca35da2e8c3290519085603885d11e563db410a8f7086e302cc1b88dc71b6e379c232c56f01a2201442383cc86e310741b88e671c92099471c4371883a01c42e88f2b1ee204242b7926484cb07f412082e30fdd08d61328d8c83a30a5c447910b17ea43b2059d385097202cc33c83d10c0211940e88429046a1c2494782f300a208fc1b880b70102392c9df8e4c86e3180421482f30e1208d471c8e271c923994731839d0ab60b8c20c837083a3464c05981d10bce35dc71a94d71c95179e2f381d118260f4405985cf08ca01fc0e2807f23ca04344229039203e219432a8d8722be2b546bf45e783a202cc6bd8e391c92179673182432119086610c809a83a302cc19481d10bca120c6bb45e580fe177668f8d7e83a302cc0e883791c91173e52b9091093b020405b4465a3ce127423280b3232615e403f81c5193a35c22bcce11193a392a24ec4650166127420884831aea)))) (q (q (ReplayFast.packedGroup 6 0xf9c0178038803f00ac1318027003d06261b48dda804f235485d8026825f01fc03c84f4824732646f640ada0ba4862013c027084a180422280230a7a00ac0d08efb2166129c2529349004e00ac212860104ba191a052c5290a7e3dba047c8bd2066076a01ec0ad011e0294a3e8f04805b1114011853d005a3fe401e40ad825e149478640a58a62148c781408f8a8a3c7c2968f0e806300c429185391edd00c67bc852d1ed9009e015903d005606841cd80a50b0a008c018867b0c6618c431781bf023a41ec013905d05ce023c1db83870905023e01585850046009c82e82e7034218c40df862f0c6602b2013c02b0342161431881bf0c5e18cc33d83bb004e287c0564027804600dc10d802680631114052802b0b0a048c011853d0736180404790691d22063482e83b7031202fc0c38031039a332493840318b0a048c011803b088a008c29e803103824d2a0c4c02b0046111429e8037039a070c6649271001a047483d8469016a2874556848b1549023e052808f0609048e2c780db8046411c01b408f81b602fc01580230246070c01a8fe106821184102808e824700ac2c2802320ba0b9c12e8d8e81b700ac011905d088a14f42c281a10c0200dc10681cd038633240c4811d037e003425982730c720c3c16f80db024506260c48395068649c2182cbc9023e11a45554205888a008c29e84b105bd07060e3863d0c76173422280230a7a42ec00a8205248106361da912327c902b60158601248202b40c64027804e03520dfc445004614f485d8312815b1c649f340a58056008c052811d0a22186c0e080ab802a036c45640a5865e00ac1cd8023015606fc288832505ce009c34f80d50c36070400a8333014a023c18280ad076e0622199c1c100460c9457693e3088a14f4199813706720392013c44500ce35bc013432f804600ac0df86410a220c9457642b58046111432f82b507c50c9610d8325006d06fe12e802a81570e6c222802b0c0219ec98286110046186c10680351fc250f4055861d037e28ec86641bf8c220e6c015861b065e00d40118fe10c3a141c33d864122ba420c0df461da87a035230dd263005501b6036942a8c2300ac3088023006e086c28346118cf600ac12e8640867f0cfc302cbc317360d2c5fc450795da141a2f3d1eb0055173e643801486a3173c5e38b8b06a22e922e7caa3151a0d2c54145b78046111432f902907c515e622e807900fe361a2adcaf317e231443b78be88a7b1b9ca024027806611148f180270cc24f620eec1dd176a2f5a0eec1dd06ae0d2c5e041dd971e0d145cb40d581aa03860ee80e101022a9a288c507005502c60588de6867f2e445de833f17b5141e0cf825d03b10e561cc83950ce512f6084810d1bc512e6a3088c0890729fc53a8b0d14d10dde3a9854b0f6d06361bb818d0c922e741a38bc487374b940154377873646d40c6412fa7de04ba1b8c0f51d5d0bf62b782fc86ab11743758f7a865314fc22e431389664902179c0f11b190b5e23884f68057464c8f3802a82a7379c3758dec8057120c0a98445064600ac24182d702a6111406a835506e1054e16b815305e649e418983771cc50c4e0a982f3020e10a42418601216612542db40d581aa424452b42f38056120c46a820b05ae0bcc60981530a22378c6bd810701aa0b5c6bd802b0cfa141a0a9d1e702a50bf62cf94be82a700ac16b8da51e06120c46a8f0702a63b6216bd1e70906235401582d7097a0bf4189807d08223884716861723b221243e78b5686270bf424182d711aa00ac1948d73062632dc040825914ad0bf6039848305ae1114191848305ae235401580770822367c6d58da900f247646d0903910ca31cc1aa8db085af0bf403e84b91afa120c2ad82fd082223546c08d7523b2211480f802b010235dc33e81070a7a0b5c53e42fd8906104425c88d500560bf22adc4b909062354015857900fa00ac24188d5097215e42088d811aea35f46bf91d9108a407c2ad457988220bf67108d7305fa38b225cc077005612e4271c435057d12e60398da682af055c9c04483890600ac03584b91cae3d8c03a8ef6897301ac01580b709060a5c0408e46859301dc1644483a4f200ac03584831cae37540378ef6890749e405b8297059301f46bc429780ee02da015d1e70055085664e8eae83cb091c0a54159a942398a0a8c45d1eda052c7b740b19f663f1c0a58fba8057054401584bd03ca235422281590162085414b84b91c710a5e14b8f7100e2399a14bc24d0bde03e470a80711d5d08566db8de71b8e37b42b781fd0dd6171c44f87ff01a105660a88159005707940a888d5005635ec71c8e671cc6054e1268610805707940a888d5052e085414f8155088a180433e9305050609647d487f5204e0dc48f782c902a62fd42d68139001e234c7fc802a852f07940a888d5052e0856241841d042912e60388f2a890736dc6f38dc707b315bc0fe8241182632ca1d4d44d23b10c4e6c08d751afe361c2b78411238e31ca0f2c3a902a2079425e88d507b20c4c998807f03d238d430a8e1082b312f446a815887b30ea40f2815111aa11146c08d750ade10448ec88470f7e0c4c0588d771b0e0f0e0fe914682b3111419481588753054422281e5062602c446a80732666104421a80791b6611749e091d8816302c416d431382a211140f2832911aa) (ReplayFast.packedGroup 6 0x2efa100cdc703f7045c92141aba3ce371a09dc24d026f4e14795412d858a01aa094c447005214b421e874910d2218432888b910ba164488d83e307ea0b5a059c64d16dd01ae020801f00d6347c0598f470252479c6f5412984820e7c00f8305083a042426e82e30f924dec3f0833525f204b476240b380d6347c00f903d066e37aa035c041003e01ac0328f7480d7007c03580b129720292035c04100d6007c0588f35003e3494212801d04ba067c45681f324e60a1c00a40b1819e0102035c01f00d601947bf832f014b479c6e8406b803e033c7bf8f35221240f46e84041816202cc0208e651ede01c46f290431ede1da41868f4104820e7c00f825f06f604ec5a54041a3ce02cc0588769003e01ac3a480a5081606ac19e8d7b083a090c303839f008209ac15381fb1c2a044c2548129184204dc93f8b6f17f62cd459641fb883a07de5ab87c90fc203e47f6412d8112026a020c749073e35ec3b4801f0082385409481370eca2e1c1518bfa825312a408981a7003e0e52020c39f048601046548cad087a1d245ab849f0f9a1f1440f888310ba08049fd82b10bfa07ec0fb852909f61e0c3c084f7025a04a435d847305310cf6059806b014a102c0d587490ed201c4226833d1b2212a408981a7003e16a41718acd177e04dc3b2433d814a01ac13880b3081606ac0388749084a069c3b4801f067a022407a8ff51baa0f94462444d834e007c090812b1b22044c2548395a62216a493f8394881702940598c1308161134731832f1af51136038845b1bc5102e05280b3035706ac20541e59a72079463f440b861a38e20d5c30d035502960358749016602c43b4801f1b8e0c3420580a508ce04dc3b2844c814b3cac6e3841d1c923abc5ab87c510ba02947af444d889a3caa233c4a902263cac00f93110b5249fc08482e31511102e05880b3061a3cac6e3832f1ed901ae05980b1003e01ac7ba40b3a3ce02ca1bdc42904be181c1bd864504721c4483743af989e33b45f340b3803e02c416280b2868701cc6e84325a852392a059c0b31ca6030603f8d84816701cc03c8dd08163479c19283431bca007c6f587491af61da41868db701621094171833d0b720ebc06083e5089e02cc062c0c509520b6a060c5290ed2437418380c108162edc5d786f7030e2fda19ecdb705c6379400f8deb0e921da46f3833d0ade317490f8bbe881714a45db84d1175d0d0e192801f01620d0c1cdc2c51bf90d0e20884251fc631ca192cd4906860e6c126832507f63eea192c30d01620d0c1cd840b0e92007c1268769084a0c92226c11309520b8c08485a91511102e126801f1f8a0fee08485ee8737007c3b4830d0162109419e83431e8e3d0400387490dd6319c8159202864b0cf419243439a920d0a1cac2e3177d0d0e00f80b1061a0d0c1ca839b07f601cc73c43fb882e0ed6a388288873701cc73e439580e638f21a1c417084a31cc4318841299e422a19ec7130ebe41e49d9432584b22dba058c33d0162378c1a18de481630cf46098769061a02c47d88f4121861ca4087902081630cf4609830d072a1d241cd8d491e7e09343b4801f016215bc12c8b67064a2dba1cdc43d0e92125c291832f05261ca471c887f10ee21ec45c888310ba40e427d805b06d21dfc32b85bb07950e5619e830d003e3edc1978f46867b007c19e8b3322c20cf46098769061a007c29683950e920e6c6dc82b31be2153c62783af99da4e248b4439b803e0cf41ca87490a5a1da4394854f189a41e462743959bea0d0e3948c74867b007c039833d1cfa39bc21982be867b01cc609830d221238ec199c36905670acc1444305860a3eda197c24d02950c969ed875e816302c4003824d1bcd0c3600f830d115a0974828838f1f120a746c7926305ee520a18cc21f24aa4662189c0731c950c36131927c86132afc3b88ac2860b052c7df43038c0e097432241a18b362afa035cdeb00e239aa015c6b91f11009e456877b1b1d007e2f3801f005646f403580270342028215cc41f16bd07ce12e81f282931044229414182820522022c04508cd023e815808e8527108424242898822476211dc40b047509ce00e919882ef01e40bb4125885e0492054c3d10151086e2be83fa840b192c14441f1a9c244e20f5c41f15e1078620d8b06839b007c9da41c1803e47ea0d9c3191041014e2138052833707840cd41a18342007c015932320ee4fe20d0c01f005646f40e6418d830600fa0c4c13d032102ce1b48dd4803f00ac81e802b23d6009c03580a1005640f40158263004e06340c4867b0c0206cc3c6801f239619b495181eb0572075200fc189036601ac013818d0f1a19ec3008c57089a02cc0c48027031a1e3433d81a100560ebc131801f0cde07ac90c41b38056098c0c4867b22050626015903d031106860d982b90cdd06260d081c100d6009c015867d04c6033c10b938b03b607ac45e8b27031107360358027052602820e0c61300d6009c310818d005618042be85850c5e18e4186802b004e01ac0c6862f073618e40e08601089a0cf41818c56838702dc77b41c1a07a028201dc03b16ee43fa0dfc8bd07ce40cc1f98d5883270e7c30240d98322064c06c811c831b00ac81e818d034300ac013806b23d602820c6c0270056180433e8263279e1904982857d042e0b3c00f867103d616cc0f881d30612)) (q (ReplayFast.packedGroup 6 0x68653b8b308327447491b417f8202286a0b1c2e3011217440de415788ee395a0a5c10905dd04d60388e628253358c73140f9848a092c6db40b3816604a407c8f851f06059c0398dcb0ad601dc77690431ef204b60f591e481f304a405980f900fe01e409a812d004a39ea096d043004a39e40588e6e825302cc096814b02ae04a40b18e4c82d711a46024163a086138c7bc415d8a664c0c0868bee82af372c0398166829704b4059814b00fe01e48218134829702cc0a5802500f239ea0a5c0b3004a01e4737814b024a10cc46a8e7c829714cc0a4886310f24294420815d26a104d60128d7e825b02cc07c8eed02d604a602b816681f302cc012808122dd02ce09480b3208603e2094cfbd01f202cc20d8fb108d2156407b8ebf02222aaa07cc0251cca3dbc0388de481673dbc0128e6500ea3c12058c56b083e01961e388470a324b52029c05300fa01cc0678e3080a736bc03b84f0807b151409a4029807a00a401880531e0a379403d8f6e80a700f4014805300fa02046e54053806200f40148da900fe3bb201ed2790052014c01e8de500de033c732403d8052014c032803c812301dc6bf406580fa014e01880291b523c1403980cf1c5500f603b80cf1afd00a6058802904be1094028402980ca02c4212803d0a6200a40188769003e02443a483bb077202cc07c8dc700de014a07cc76917f61d948e887130295014e3b483b907763924029801f17da1d949c483991d4d02ce2128769003e19345fd4091803e03e2032d279019e007c014803d016200c40488749074214c43b483af04b2109400f864d016601940938d7b021209345618e3909aa0c0a058c03d0a6200c43b48553016204a207cc29b1ee902c693c803d00520e8401887690aa614c400f80b1003e3edc6f5832f1e8e01bc8dc8e6a81631d241d740919bd601bc0678e6a807b00a40188769003e3c2c3a4803d084a024477483bb0ac62fec3b291d10e2641e417a8193115a4f12048c03100521da400f8f0b0e9200f42948259084a04b2029c7690aa900f63b48553007a007c0588f0a805300c4014829f0a5a1da41dd839f0aaa2f9a020c0791c6100a60188041005203e404880530a5a1da409ac5550251014e00f8ef304be10943b4864d00a502463b4801f1ba236843a4809081f3033c93c80f880a714b43a48053189d03e60148041006203e2048c5550a5a1da404840f984b21da4296801f29e61d2421280f880cb2b9c0ab8bfa8053010429680310ed2007c2a98065019e00a4094c3bb07722f9a014c01f00523bca048cc4f075e1d941cc816315bd01962968769016201940bf8e5280cb49e4a7940418062007c03280cf008201f4014c4310a5a02dc0a4844700521d24218852d10c204a4328885d04d6164451a84fd07c50196048803100ca01f402380e10e92109420b852d0ed201cc096826306663882096c01f01f3193414240918a5a00c43b4801f0aa60244058c749189e0ebc8e8907917aa0d1462640918062007c04880cf008102460188065803e01f4a62404180fa3bca018c769003e0104018809100ca02c47b780f90226445c97c8de524fe0e7c0848a9b070e0edc196830903422aac2688ab881f303e40fd8de481f33afc7b7806b883a091c07c8b4080cb00c4020801f00d6445c1cd8041003e0194018807f058a3e1a035c031003e01ac16291e71bf901ae04880310082007c03f8417084a01ac21980cf1d6607cc7978b570f8e218c07ec53f0291024601880410ed203f488b8c1301223ec46f28729021e01947b7824700961f2c80f90c30989024602080fd222e00c400f80911bde4d0c6fe40fd8062010407e8ebf025a479c6f2412d9f621ca43b480651ede091c861941c81fb00c4020801f025a04d407e91e71bdd03f6096841101fa479c39485390866104454c8d9509322aca07ec39f1bfa3f4c767903d0a721ca407e84991eb20a942604135803e0104018812d23ce01946e5412d80fe04b40d5813500ca3de20d5c0651d6504d639485390ac2407c4338edc825b01947c3409180fe0104018809108660194a148f78812300c4020801f00d7033c7c34031825a04d40358031053e1d240208769003e044c97c927f15860e7c5fd877b070e0edc5df832b012229120a8c22d1d4d04b609a842500621da400f815103e606ac09a842500d61d240968031073e07cc5fd81e524862b0c100c0f51b21079608b8db705c605ec5df4151826a1094035803100821da400f81f302a206ae3b291d119da1d7c83c82f5035505461cf87490ed22fec0848ac3030206145228c4f14ee0a7c1db832d091a319a0a5d07905ea064c94b863e826b04d48f38c12826b00c4096813500d61d240a591e71bc5052e291937111c221e408694de826b01ac018812d0e9201043b4801f008e0e7c0f282470296054409a876523a233b43af907905ea1a6c1738192826b04d469e829f17f6346400e8ea714ee2eec9ea4151873e1d243b4801f02a21d948e88ced0ebe41e417a88ad03571a6c174819282a3011c25c8ac317f606148618c4e806304b401880b1040200c4035874900821da400f815102264be493f810915850546058812d006210742128eaf03e607dc7954031825a02c40d5812d01623db4018806b0e921da400f81510e520a4c197887f1e56220c45687810efe49fc1a98c691a56) (q (ReplayFast.packedGroup 6 0x22412482710bee10ec00c80431902106c0f583c9286e438c23a883f0f7610e42b3857109421ff20f7cdeb070237a2094cdd5245e35ec6f481291bc6075c23881eb88364fcc1e44129a2be1d4c224854b190631fc25a860d025219b40f7829503d63fe426785d70bb62f641bb43878a9604e499b811306fa49740c7878d0a290df62518139266e4f241bdd25d2845043e087824b08464ee43e44371816648bc9f4933e868b183433643038ad6536a0f5c5b30d3a1aac89681eb1f5d0a466f181351ed904a6306829111b502ce00191e7000602cc181812908ba0d246e38c77068a37242128afd0e6e03ac0898d8d01120cf49c28db2868b461c6e54129860602cc0018129068a109430987f11a3e37fc6448afd0e6e03ac0898d9501120cf49c28dba86a7172c41343458166000c00f81291666458468f8128865f0afc51b4129860602cc001801f18fe37b46f28deb19060cbc2128afd0e6e03ac0898d910112073c6bd833d025236da19ec2e31816026c2b287e3108a0f320e7c08904e23fd445d8dd50fda0f943f0909b039e026a197c32f1bc9063625e824105c62aac5ae8bab15ca0632181c0b306063eb46e34303867a02cc001801f068a109468f8dff0a9a1cdc9e48d952606022407a88450fc6026c17183031b750d165998450867b02cc0018ded1bce379419784250e6e1194199c3031b6d0cbe6f184970a3e12f41de41ad803a0f946a792588167000c05981ad08ba109439b940d275d02ce0598003003e01fc193d303207221941978f87064e3de2197d3032072219420b9324864b1cdc03993af047e4b440f4430580e60c920d6c07f0167000c059833708ba3dbc1778f6d084a153439b93c91d5e127c0d64273a3ba3cac2b2814a835b1534212873727923abc00e8371035a4eec11f812128b1072612386a4825316040e482728167000c059812308b902ce0948f6f05de3db42a684250e6e4f2475780b3093e3db42a684250e6e4f249dd8eae8253007c18281290a9a109439b94e1279201c46558e6b1cca385420e8afd01d6091ca6d91c10aca17d48ee412980e239949c28e39048604a2182c3050a9a109439b93c900e2399c1818e151c72090c30a430580e2398c73282ef892e519a16bc5650ade101479542d5a17e41420b1cd9102c636da0d6c737084a022c0d694da85370a8c06f80a11eea3db47b8829b1c910a8e6f58dd51af6378c6f3829ba3ca09e68d7936481bf091c03894c6816739240958eae800702cc00180df04f20a6c7788f7300ee112a14dd043050f3dcc8c38f7c84f3037c53041ab847e46fa06fc2870356000c05982d70536037c03b80251f02392a06fceeb004a109c711928f009e4c0c30b827901d6037a14dcee91eda4a3c0b08eae850f02cc00181ab1a3e0a1a0b5c3e502d5026642290170fc6001404c4287804a392412fd0431eda107c39582a305aa038c795887b1ec643c481c82b91ee106ae0598d1f0355071e07a8089167606ee69988ba8357000c6e38253275e371a0acc073102a30fa04fc09f1b9900b6938802c82af15cc208859f23b103b685781488007097c01280031cd20c14001815920862982001c00302b202cc01281571c4e0354213928f00a2385494087ed0fc203b412d8e3881db03b47f64157804a01d406a8427009e014407581ab0fda096c81c901d029d000e01281592086048c0ac90430836009405981c70006087c8c580a127d232c46bd4003a086000c6bd8db70fd6028446a8cdf1bd5000e82180f900e238e400188d519be39aa001c0710ae6028421b8157203a536c423883f100a212c1eb800303760d8ca3f41c782b2410c01281c727d235ea0e3c1c7004605642a690430836009432d8071018e379c2b5824905260f24a3181e1108e37ac38e87bf10b2111484183e31702164445185c303ea1ba401b829b1ff1071e0ac9043004a071c6bd8e67049615aca0a41c782b20a1c8218025016601c40508de70ad609241f38b53182a11dc0e3857f181d0a1ea4683bf208603e4143415982b20bbc23e80791f690cb60408a2a85df02cc8c382ee860b01d478442ef8166056417783050657125c28f917501d60ef2182c0251e8a0c14101c51f0046125c12083091f860f9401c80b9059604341718202861310642b781fd265a31ac1b183bc860b39a47cd82f5883232c2177c02502b24cfa114c22925a9056612f815885d3515c0a4415982b202cc01282d71cc60ba417790f11f6615ac878824904b62d9c3588b5c85df106c6588f9685d33cfc174802305de235466f8fb685df3cfc2b9824508363ecc0fe9041114632840ca85911f6e005422290d285d33cfc3f58f9685cf0b8488342a5a91a125c20d872b05490b5e14c80b2854b4b5445288ab0d66407c25d42a3a03a21f416a429b8f720e343d74299892e147c3958c6a81c7006402184371e76038c90784ba82b3056412fcd1f016505660ac80b3004a097c6bd8de31baa3cec426887905a9097e012825f01650a1622f846101cd05660598d1f01660a1407c802502b236dc6bd81c50ae6010c21f849706fa37ac46a8293877e0a1e1348b6682b301c471c857302b10a1620d802504be071414290f11bcd0a1628f82b9108e211428c901f0789097e1258071025107ee1c888cc83d713b43d741e584b62db20dec2e31e7d06ae9478b370c2d) (ReplayFast.packedGroup 6 0x8c22183e523160f7c29e80da805f032c0f8802f208611a4059922f0196152c09b9043023a05a472c842f260630ac41f884510961f8c00bce170112295495b80950136005c05c82e3233238ea0f8c02f0196410c059854b023a48bc0f8837b1c9507c623481691ce639c42b58c31077e096c1248b5c805f02cc2a581f12176008c221853d060600ba06dc293099d00be0659043016603340f8811d08d2152c917837b1efa3dec2b59303186230ac42287e3005e3ac452a8089012a02e424680db186d07c608e80cb208602cc23484110a9604dc03c832503e1034642580d0864b10d42a59443109a218c5a193631d624c0c0448c2b108a12243f18d2685ab104416a8e13193a396216ac2d51ce239d457c8e3a85ab0b541928af9193a383a192c0f71c390b5607b8e1883e33d9407b8eac81a3139c8b68b42819b01e408e40cb823a02cc9178579019a02cc08e80cb01a207c4221832305a907c6059922f019a03446bb8043023a032c050801903e216e416a842509461cdc914838701d636340449303067a20fc4228db30f761f8c22c821f21bd0b562a58dc90a6611a461541f18032007c6e8841107ce37342ca91ad18320b546d940d1823a02cc91780cd0196007c0398e530866034422194290646392a068c0730142034419280730822392c2999321108a407c846810b29ae08fc2628e350e3a4b42068c01f1ca610cc1f38e4f0b2a50a460c8e4b26a616bc30191dc819b02cc065801f023a48bc03f8301019a110c15f8323146d0336059922f023a01fc03c80cb003e0c0415f8a37084a128c39b9229070e03ac335833d03e635d2065c0b3245e4cfc0688345023a02cc9178d77086a105422e854b06924c0c423883f108a14647fb87e3071a110c15f8a3709464b840658dd1019a0f9455e9355180a11ec23c85a708d61cd40f840cd9b9a15aca319491049e0d841b28db30136021c42c40cba2be235441e8d8d1b9a048404480f50196033404d83f5068e4a1a1c6c11d260640e443288450fc620fc42580b3245e35dc21a845d0142006415f8149146e0e1c6c6808901ea4ada1a2c11d260621243e7841504a65022068c0b3245e4cfc08e80b3245e15e41c6811d016648bc03f8079146e4c0c4238519100a0d140688d8524ea35d4878807900fe516c6c040d180f201fc917915f11aa075c6c08c870ad6034442c8d74868b02cc917811d00fe01e498188450fc620fc42588470a320e3451b8387068a361493a8d750722087c097c07f00f219ac20a8249025e493c281809a87230f9c6c08c050ad62e3460a434580f201fc6bc842f08921d4c0eb847107aa16441a2438d823a02cc917857906f712d4234811d0166152c0b4c53318550476059811d02d211748f382159ee6410c7b6841f042a03dc75742158a96410c088926f02723ff40c7878d042905a608e91e702d10dc61ee93570b9d05a608e816920860c667dc8fcb0e8232348218fb902220856234938e82d302cc2a5811d208611a410a8fb50492106c0b4831921e2462c0de934f17550c66821922f1cc604dc7cb8ebd087600641e4808901ea20fc422884b0fc62d0c95b8095013611c45ff80b905c206f445085e3063105a67da8fb30ad62d740b48c30842b410c234854b042a42ec01184430a7a00bc139830387ca462c267935505271d5c1d585d90f6d09ce11682490e5632740f08ec0845b3274761402f8046110c29e90bb0a96044493784af0272457c96292bf226604cc026818f07fe3ff4116802f219a1d443c68793220209cc1df83e50ab909ce36c86b70b56183a10ad04308d2152c09b810d042a1c7413984190a9604dc91780f723ca3b0c70a883f108a0e04425901f1d8a2d0c62084c2842b0854139cc9d1d71085620c854b245e085407b8ec3271e0e040c0915d1d89085620c80f723ca3b0c70a883f0e56212c61792e7147904de088926f095e04e41bd90ee823b02cc08e829308ba152c09b84250e6e4f246e38425083a181c0f98272826f3db4234922f1b8e04dc7b184430a9634441a48215095e04e49628cfd275e4b8428b847b047e09343a88f2b10b24d2493891f4826f108484682d7049a04dc7b842d7803e3dd472482d725390a4e08e80b3052637b418180eb097a128c914430381660a4c6f6811d060610942a5873727923644199c089067a0cca181c0b3052637b408e8de318260c0c234837101ee36421b8c4430a96320c63f922f095e04e49628cfd25c2145c23d875106e2379c1f29097210a4d542f985a10b910dc600f82fd155611bc6db433f8f6a1ee45fa937f067d0c0e6f18c130a96007c6f5922f1af609c46418c7f1baa11a41518c9d0792364441f84af02721f4442591df09ce2d0c2c88471217214543a892a7210a18fc3c6878703222ff401a85f08527042408e80b3245e0a4c09184250e6e091ca6d856518150a4e059922f01bd047608e82019b8e17fc7b9412984a60c0a08ec0b306e237a46f6854b023a04a46f58201097a128c221922f1af603d46c881390a2e1d1c46b88b310824a12100c4bd070e0802094c11d22be080208ec11d1bd637a42fb81290046092494394371bce36dc1f28ffa823b37a409488d51bce457c124811d03ae321c2b58859052504766f48de3023a1cac5559031158104a66f4922f1af637540948deb03de378c1bbc3871b22))))) (q (q (q (ReplayFast.packedGroup 6 0x7ba015c06b002600ac09a810f267d01ae609806b004a0074917801f0182378c6f38de51bd6147c21e849701be36dc0fe856f23b22be4451883f1baa164442e8447119a4da41f140dfa45e37946f3801d03f60f9ca008dd50072083410240c1848e12f4352406b80d6037c6f38de31bda304c00980c10d1e0a8c1e48845203e004c16580f71bca3644221854b095e04e428b879708de063a060cde3003e02c46f4406b81be379c1ec8db6805f03e41218f4480571a140914027a91a4b52009c06b002600bc01884430646004c8f38027002600bc018922f0056007c060818d9b9205ae18082be818300ac01780130062009c917801f062650a421981c4804f00ac6e38013005e00c40158f6d021601ac00f922f02d63dc428780271e5500ae0358013005e00c422183230026479c017818d002600c400f80c0804f1da482888ad033e09749c2802b24fe074c04780271a562fda060c0c1086648bc03f80790a3503069178079018106360358013005e00c422183230026479c017806b002600c49178769031a092c03890f101fa16340f9424b805e0634035876921e2054c07e81f388d230da0c6c02f00d6004c018922f03e60f941258e63031a38e2125c06b005e004c018922f03e60f940388db71bc6063629a8469031a30aa0f9cc130ed2092c0388e671c7216340f9424b9826379c6db815303e715bc0fe8888837f12f4a69406b802600bc3b48031037e01ac21281e503e501ae017824b002601ac018922f037e40f4050842f060a0942149c2bf1c950946009801f245e40f40e2802f26863722125c013037e40f40178031245e01ac6e3841d270a3d8c16b8f70837f06fc009802f006248bc035801f23ce07ae20894a7038b0d0c72941bf80d63cac0df94b91b8d01ae009802f00620714035922f208601e403f8013003e3614162802e80d7004c0e29043005e00c4917876903ca07ac70a806b1af507ae0178769002600c40e281e5084a07cc009802f006207148218071073e10943b48db704820b8c0f28d91011203d4199809b0e3a2b5a0f2c54902724c4419c8486838b004c8f381c500fe00bc0098031245e007c180832e838b004c0178031245e071481e801f270a0a6a0e2c013005e00c491781bf182607146bd85e51c7107160388db71bc60f24423882f097a0d620dfd1e7002506be138865282b301fc0e240fd87e647dc819902b1689032e21a84311afd012621a8d78802700bc00980492086104406580fd1efa1ca40ae40fd802600bc0658049208610443b492ad01fa1d043938159004643c482e86fb18ca0d548558769065210d47984159805e1da43938329034e011c0ad8c1f07ce16e410f8b2b035e203c3ee8083086a511a07ed2ad002600bc0658049208603f472585390e4a0afc1f78c6a81fb004c21a8013019600bc3b4804920860ca4208845310c6210480e91e51e59032e0658013005e01248218769255a05643a0839f00f239cc29f87291872313460f80fd17f21aa41f28c650dd60f020acd2ad0196004c01780492086104403c83731ce60afc1e4842f0866211c72e8e870f7e23541e08a6f0785032e0249043005e1da4065874100264ab403c872701fa008c878905d0df631940ac86eb1ce1056601787690e4e14e4626825b22ea2db484c82ad17f103f660f83e7043e2cac15581e48197004c0178049208610449568079049203f40b5948d0196186439288a928fe40e415c800681fb03f41f8842f286e38da07ec0fd057e396207ec0fd1c7614fc0b440fd8a72114c5e9886281b738dc27c8e588197523c71d404994c203f4009802f01964ab40248d77086a0332024d2ad002600bc0398049043e14fc20a918b28a2391a024c02f00e614fc3b48e4f0ad61bac59d80db108e40e401185190f7e219482e85c70b8610b437d81f50b220124625803703062ada07ec013005e032c95680fd1aee36cc29f843505d103f69568013005e032c07e85b900e638d4128853f28ba05a40ac80a081fb523484588472072146443280731c6a0fa407e4169882a10bca1d40cb8196298206dc3e7183a40ac0df40cb8026032c12492ad005e01fc03c838b1b0a235402e80cda88a06c2065d2ad002600bc124807f00f2360429f856b0dd60e7c39380db0f09004e0669043005e004c0658f72819b0804009c013208603347da802f0ed21d041cf810d0e5211a429a8aaf185e06145f140cd805e004c82180cb88d21da43a08727187102cea4683bf18b5004e53080130196092c017841b073e1c9c08480b2802700bc3b4839f04921c9c03880cd03c2379c0b48de503e2364404480f50336375401183e511aa110c1ef8deb0b22110413885f7284a004a0cdc043083600641e481eb108e20fca3f84750a3220bc42587bb0c3e188c1b584e70ae2066a0f8c5490952044c09c943103e22354221902c83e3044c09c9431266e12a42a4837d24ba1c44a34851282d307846f3811d1baa23546f580130e9221aa08ec47703d5036e6e988e0819b1da43a08de317f214d46269099097a2b02065c0251af502ce956804b0f9a1f2428c882f2072187c1b793170aca15cc1708e671c72087c698402f8196410c08e80b3245e00bc22e80cd1cee104429991e5188a211c4228e1f0a32407c38483c51d11033601780cd08b900be06591e70166152c0f8802f2176) (ReplayFast.packedGroup 6 0x224c8218de5190231f46db8deb1baa37b41cf852908ee1d2407c83eb07da13dc442888b110e210445c8883109e21b41e6911b0f021e0c90584910ad215d4137826d0e3e0c7c000801b1052115c34b40f9803a21bc05c936e80c700448218027245e0074885833700c6104406d80df04ca2d546da40df9a3e37e206dcd1f1bf9018e6f28db71bd637546f3856f03fa064a017c2eb26fa0b94190869b1605009e01780270022004c03180db01be03e2087cd1f1bfd03e6008802f00c6410c20880791aea09946c040df8d0a410c03c8d85058a361a06dd043098e01e46c18d8528ba35d2062c11306764c048fc406380fe00be0138011005e018c8218db701b6004c3428ded1bd635ec6418241018a0f948ce8de5060e14a417180df1b2203d40e740df87ca008c01984a9022604cc06f80f90baa425ca4c8a6b06720a1207cc03f27a64f1a06fc425279218d459e40c5a086004c06d86851bda0e7c6db82411af637ac13880431baa006417180c503ca364404480f501361f943ef87e3103e1eec42282b103520f32062cdd51af6379422780c481b7410c6f58db719be37a2031c07106f100be01380112086004c035868f0a9a1cdc21293c9005e36dc6f38d9103fa15bc12080f502c500be39b854d084a4f2412380711c72399c30a8e14804f007c0089043267e004c008801f005e235403590430d4e009c263854d00fe52341df826916c601e46ba8d81286e4074a3f852703fa40341fa883f1afe4cb40028ff722be20f41b192891ae1009e01788d5291a004400f844500460f4482186a70c96009c0318c8118fa36dc6f381fd03c247648069287265a228c41f8005032e06641fa85fb0d8616442ce83e3112e11c442b83d280c70044821801f005e23543538027291a01c471c8e6703fa17bc0f08363265900be00f801120864cfc00980112086007c353806300fe01e40508d7502d214fc2bc867f005d018e0089043003e1a9c306802700c635ec6ea8db70ae61fac1e58de5108e20fc2a48311100a1f4442591df04d60a9c0db81951dfd018e00890430026007c013826900c619fc0388e6d291e38e2031c3e7077e52345a7402f898e523403c8d81268235d2013c0f9005e37a200bc01d26de0f9c91d401180c6430403191e701be018c00b80230022004c01383e521e2462c9b781f50baa11a49aa949907f2110c841804f00a20d040c1823f032a4d6423e90411c75009e009868f00c6004406f805f021e009c7408e41048214cc15f83ef0611009e12491cf004e001c454903905710306a1b83f1057d005e03191e700221044060806301b601e472c842f2606347c41f8845207239bc42587e310ca114c28e8137002d036e06080630026036c0acc21f044e441c2ef8a1f1a95036e00880df03a2036a06fc07900210306031801101be018c009868f00be00440608079021f0044208847d14de39c471d82492681030603180110182037e00f8709207a01e416a40c1802601ac03180110d1e017c23483e70182152c9ac40db81b63972060c07923ca40e44328ad51cf64aa471e406380c648bc00880c100fe347c6f740c180c648bc012801f0022030459982be818301fc0084063802205646098011002601fc03c806302d6235433f8d790af210bc99c406380f201fc031801f02d5018e6c0933f005715ac09640118056430401591e70021017e7c9912122ea0a5403140118182004402f8fb500561c9c124947f1e7e087c0c7405f818200443b4802b0e821ca402f821f08d22c7c155810e80bf0044394839f0ed21d042348be300be3d14171817b1759017e3948769271e426402f401180560c6406f80c121e2004c33f81bf1f6a34ec69b8fb71cc63e5c20d82490bee09c40218019087216641e490e3108e20fc2b8851911721f444258d0d0c46235c993913d0e0a11548b88010837f030401590f1037e0cac7de854b026e08b20dfc0c10056087c124872b031f11a4087c2271f26096c2c18bb916c1037e06f8fb91f964aa47a440df8182004c33f818f002600ac06084690066037c01183e523164dbc10985d5017e0f841ef86e714d60fe422190cd0d3e1ab42308051002a08ac3a181bf0e56043c7a241bf96fa0aa45f140df802600ac060867f0832037c0df8fc91cd23e6c13883c905ea20fc07b8fbd0fa2212c761854b23be49ba0dfd1cf07023d1a0c7cfb51f6e337c79f41238ae64cb2071cb812106459a060c0130d1e00ac30680c11f2644048ba838f00c7044407180628183037c0608fb51e7e3ecca46841b03fa06f499640c180261a3c03584690182457c13940c182460efc1f380c1180252347de4135899a0732091c0df024638e47a282a51e81048e8e7810f84063ef2071c69b0d56161c13340df848209247a240c1892e030414c8f4481830bf40868fc3291a1cac62a402b802600ac3b4806b18260304012922f066e378c6f2938508b636da060c01300561da403580df270a03046bd8de3002600ac3b4806b182610ac6f486910e4a23546ea853501c6379418b8c451b21037e0608d7b1bc600ac6098db701be14d400f8deb04e2378c1cf82410e5212f40df887f10f6207c417903905622d1c1e740df9b6e37a439280f928fd0306888829080d71a5400f86928057004c035802b004a1a147dc91111bd900ae035802b1bda004c6f186850cfe)) (q (ReplayFast.packedGroup 6 0x51ba016c07d0059028603b8f10813f149c6fd406b8a4e3f42031c4b50a762e7a02ec43500b9017e30394e6809f21e417840399c3a007c70d40339cbe007c72e402d9c5e007c718402b84b208e2013c01d074a068401b40178e5610642b9901d002e211c1fa943480371da433f8002802f10647d2400d833e22b419d800d05be49c493140139ff20642008c01b23ce009c00b922f00223eb40098017005a00cc0d681fb002200ac013402d804e00b4008801300361a1422e8017245e500c208853f288d00b601384110036007c00b922f002200b46e68dcb1ba221d46e2402d8036007c0138017245e00441f3801300d6007419384250e6e15349e4802b0072500405f820d005900ae084922f1a3e3e0c2878f2e804f00446e380170022004c019802703f606b42238f2b1ee24c1c98c850e804f004420e801b004e04ec9d7402780223d8c00d801f1eea005c9178f6f1ee246c491b401ba55a005e00d80110026005c821802700561a14214903d08ba0ca4027805120e6017c01183e523164dbc18385d50bd6060c0c093550ab60774221906280bf1044a23802f885e4c7a015c027002e410c00d8011002600cc015802321e223541f2918b0072017c3488307042617542f080bf08d252649aa86e714d6110c866869f0d5a00bc3a18573175230cc1ab8bde8057004401380172086006c009802b00c6056402fc4111e66017c796406380c63dfc0a68f7c80c713e452182be805f0a1c7c2402b8022005c821801b0b72004c325867f08ba1d04015846918122c6c2e985e90bda30cc61a8c3b163e0c7413d402b8e4e1ca47be4027802e006c0088e4923ce00447b9801304be3dbc01382150d21009e0088f7320863db4009867f0e8211a464e938f02223aba00bc0170022004c00d80270d0a117400f81ea802f004400d8027270a005c6e340278022006c00986a7004e00bc0318d771b9e10d40158db3043e462c04f845d294a06c204fcd771b8a289c6e58019086a0e1c6c69303011203d441f88452072212c3f18865055d018e2ff933c805f009c3538011005e373c6e4805f8e560572017c02f04a64cf2017c073211a392a015c24f28fe51743938dd10cfe15e2013c0110401006e00d8011004e00ac00f802f208637348218d771ba24c0c68f883f1b96212c9b2919d1b8900be01591e7004e004400d802b003e0632015c0130d1e009c00d806b002200ac8218dcd1b9e00bc8218b3b107e212c6bb8d1f1b96457c0eb8471190e2d0c42c80a0805f410c6e78dcd0ad610441df82691b66093c8ec88470c1a2014171822102462cfc0ca81f526fa08dc33086628057004c347806300be009c008802b1ca2138c7be402b80260044013802f0d1e1044035802b1e5a476442290390fc621949928f7922be3ac452a8fec81170b8c1f38307174500ae008802b005d018e008801b1b9a373c0158dc8805f001c7c584f91ef5009e00d80111b8e479c008801b1b8e3dc48218f6d00563dca00dc01b008e0044013809f005e298400f819f0c0e097482892490d7211b4056405d8866394a013c011003610740238f71005e009c530402f821204a2013c19f003e181c12e82d7249202b40118f628037006c0088047013e01cc71a81e907f5006e0088017a9723caa008c01b004e00949c28011004e0094212801b03f60074009806b2802153439b820d2792005c05f802d803a41740cf813f0c0e097482f91a2804f009c00d801100c600b48789043002600bc03c8d8500ba4e14348405da086087c3428d832606347c42388451afe14643f18387025d00be82180130066007c33f805d00f2142c0668d86805b00440098063004e006c045802f0046111429e801300d600cc0cf860d005a01e482e80af03ae0f6c05a8134815f410c2ee408b8036004c01780270022410c009806b00c6006c06380a1208601e42a68033033e0f9c897808b207620f487f8d292801022e6bf857f14e5018e00d808b21e2009c00890430036022c9c28de90026018c3488deb1af637541bb90431baa04746f240638116009c00890431af6009c0089043002619fc6f688d51baa006c9c28de904921c9c1cf811d1bca018c6c8808901ea066a045c0112086009c00d801300d600bc00f86a70116410c009802f00d6153442c8023003e37a41248de70ad6320c01983cb21c60784423883f07ea1c743df8ff720ba02bc8af81d7107a11ec6c88121099a034a057c445004600cc071908307c6164432f85c50b8607d437480370f660eac7fc408ba086375400f86a71bce35ec821801f1bd215ac1e5883f10962d0c23881d70b81009e0088027003600942128013027e181c12e9385115a0704035862f0a9a47c4123808a804f01fc013402d90b2008c0198fe1015e00b481d9082805b008c222853d005900be0cf802e804f006c0138071270a4fa47344063802619fc0f84027833e004c013802f8d1e181c12e905124921ae414e82f72431009e20e801f048e01c47338e6928164c5a00dc0112086004c0198027003a48bc885813f066e006c6a791e3035a111c466828f00d61a3c16d91c91ff2153439b84a707621d9c3d9802f066211fc01f83e3150e018c20880df1a3e09946dd40639b6e379c2b781fd05b9006e0138063066e0044009801d22160094342801b208648bc087801d22160b1406d401ba45e) (q (ReplayFast.packedGroup 6 0x25ca5e8415041615ac4539490812f105405b8453009f013c431405b811604a409e88d5026a1124325815b08560a7c27492e50506100c18d8dbd077e06643a0872b170602cc62382b509fe14046308c4315c60e14051805b04ee025c0984135a5ca100c6dc81351bed04fe04592e5080636f41df8741188e0af429c8dc2809310bc024413d827a04a4224808b08560a7c0aa92e50c1a0a0c201831b09961d04395813f044a1a049d081e30396443c16685a521e6142428683ad217a003c256413f87ce36f41df8c16827b04a40ad829f25ca020a094c08b0252064c0b58df5029a36e2094c08b027a04a409f816b819e05aa09fc15b053e045c041412987ce030c094413d819e10542dc856b07ce030c0cb83bf0e56305c60a87410f4214cc60840c3842e02bea498255158d022e057808b084e104a045c19d1eba02bc97280af0116030c46a80cf082a082c09f8077027a35d41f8824f250d04fe0678d9f1ae6407421a903910ca100c0d88cbe8187033c05b8a53016e033c164842f203a40e443280c3082a04fa061c403197d02be04580af032a030c01281a30083020402041a39de601dc07f41a184b646fc24040c3828e009421384a3251e014411f81a10046110c0ef8d2f046600546438abd07c616c461282f70185068605b808100ee517471a4195811602bc0ca419d8116065601280d4827b01dc2a093c31ae902be7ae813d015e064e0118192827b033c0458053011604f403b814d1ae904f60a68d9e815f02bc54e808b019e02dc16484150a825142057c08b1eba02dc0678a53049e5174029408b802202bc01184430a7a022c81d813d0313008c14f8155042e4174825930e827b022c05788d50022410c1df84031b7a40ec01184430a7a0a7c0aa819503120eb41618c15204e16b41ed830f027a43ea0c4d03b0046110c29e829f02aa15240ce821111a63fe40c4419d8506183481d8023088614f414f8155059a06747fc85ad21a906762218549007e06442db91152281065601184430a7a0a7c0aa9003001e068c89d8ff905f20c3a045c011015e008c04583e52011022e00880af0046022c0c9c0d121b504de0ce938b143e4d2a045d043011604a60d48006819b37846c38d9d085e006404480f5026d02be00880cd015e045e12a949305da0344a439102815f004406682172802002499b800b042e524c12a80af0d56157c8d140d1842e524c12a8a1f1b1d0336008829f02b612d4041408b8b720efc0459043082a03348ec88470a32093ca3d90251c1503368218011082a0ecc06491d9108e211428c87e3049e40940d040c98a924ae2045d043002210546e085f7260615ac1629287108e370c28c83b329221c745cc835b05d61b5c5ef4083816e00440aa80830116033408b80d11552004422480c928fe1c9c38e82ff1fb1034691780111be235f46eb868102d240740cc851d01a220fa08bc08b089200442dc856d022e2cec4238805019246140ca8220822f004480e88470a32100c6fb824f28f5033605b80111b7203345548006819b004422485b9019216e459d88470a32045c20187271ea5032611f8051009a0ffc56d408b8022410c2a4808b0192033434081ed002208942a49043203a21143f181b528fe1c741be82e30e4e137c6ce40cd8022100c3e9948f1c09032600890430c9648bc0038d750d0210d40668128811716e41df85b9019215b404540c9a08648bc20a8d751b6a2cec21a883f2072212c4328b4308a611c40eb8192810702dc04180c9035a06dc0df824f00220894a3f945d0e4e095c2048fdc837f05347eb41b7802210547a880691e72001c11282c5260611a47a98847107e0ecc345854b081214644258c2b17c208fca658b4306ba0d5c2448ee4835b00446fa8df11bae36e40b4945d044a066411f84088353380c3e9945c81930324127854920864074a3f945d108a1c743f1837d03430b8c26f8d9a819348bc8218301002237040038d751b6a010c00c82c52606370c41f94af070e1f4497b826b1b164c9c04480c9026d065e0d08db8810716e41df80b70022020c0cb856d0c560c1c1718ba2834337d46be8e851bad065e7a8806903423ce2041c5b9077e02dc9178011082a410c0d48573049e18ac60a8b4f0d1a0b0416182b70ed22c4c5ee8b75032e07fc0fc837516b220d441c88130fb6020c00c88af04e9065ea318196835337046ba8db5034309e459d419b80220a5a0ccc53309e5052e26e87c90fc21f1442587cd100a0424171824d0296086404d85bd1fbd065e72f80731bbd063e008818e807b004401e41938a7e370a01ec0030ed200f20c7d1e701a9063629985411b4d05ee2a085331c5101ae299806a82c71114213860d0636067c12d93cd047504ce224813282bb1b4c2c54159915a414416d838f23e104fe2a28452827717dc41294d480bf1cdc344805e811b4cdc0468549022610940af904d279104de20883c9107e211481c884b0fc6219495b8148826b1c9c15e405d804a017415f41338ea619fc336412f886a10c40b34117a91a187a069c427022e3c04974854909461124873834d01a60c52094c5491b8207b46e1411da30a065480b40f982224ac2071c2c51ced034e21383110c12111408b92e90a923c041a7834d08f2075a063c3eb09f502d61718a28815f45646908d8e815b1a1c2a68afd0766) (ReplayFast.packedGroup 6 0x360c8178541084e018c739409180ee016a045c0771ca101ae02d8101082200bc05e8ee505c601dc1b9405b81164ab471f808b00b64ab40178091205e109c0358e2f09c63c4a035c463205e109c8cd80eb082200bc04b806b014203dc25b849708010286956802f1ce63b2c7e8808903764c0a04bc037012d02460178dad00b6022c050802f1be614cc9568d83086a0242050c02f255a360c21a8d1f260637ec41f88452072212c3f18865029214fc70483b30192366404480f5012a02e424490db1686008c6ee409f8226152499b8139010e20040c5405b80b6022e01780111de1016e045805a81231044798408b8a66018e15f83ef096d016e956802f00b6360c73990431c5d016e21a802f0822016c7898df31e9e511c208802f0a3a01ac29f8fdb076603e476583c905c6017602e884480b710d402d94450291016e017805b005e018c7ae8dac80c714fc0179043013e38241d9930305c603244228d9900bb1f8c26f405b9dc2410c6df402f8bfe00ba027c12116f6185a01ec447284d00be02d808b21e2013c048802f00c6016c045805d0142096c028821f044e15ec2c19107216a352c978803c812301dc04580630022016c87880b6811700bc031801100b6022c0488081016e50fc060cd1f1c550246048808b005e018c09792ad0525028600880b7287e388a048c08b005e018c02e805b01220204017805b00ba018c045809102ce14bc05080c1255a05a47c780fe81830174031824f005e059c20a85f7255a15cca6a88a5028a3dda050d2ad1c6902460088415016e2354a1f8e231c4238ac71885f724ea22940a280c08117022c031805b0122235405080770022030c21a804300f2004420a8ed51dd615cc12784970275028603b805b0122235403180110142030e03c8ef281430174031808b086a010c00880a100f23b52050c011082a15cc127813b093e0302045c02f00c601dc02b808a8123066c031c05b022e00bc02d805d00c6347c06782250502053454b8e7c80c7016c08b802f00ba016c68f94bd052e08940319043012213e41128a971eb1024654b8fd280c7347ca5e8297019e52f40929043029a0afc7a5405da55a016468f805d005e4ab4048405d805e016c9568d1f1b52032c08b82251b76407481c8865036237fca578409047e51749fa405b805e4ab402e805b002202840319267082a22d2031c02f00ba0284076805b00224ab493380110ad6018c7118147045238a2031c0c300c503b602d8011255a499c050843100b64ab4076852f00ee0ba40408e3481db10c400880ed025214841748ed500f23882076c0110186388c0ab8e20818700440e380c1a51e185a050d2ad00b6022c03b808102cd022e008916e80b74ab4045805b01860304817842705320282061c08b00b63d740618077027e101a061c13f1e210286050840681833c6403b8e7880b7016c06083bf01160a647ae813c81833d74060408b9a3e4ab40458e79086a410c15f8fce8117016c1df808a818315ac20a812d1e96093c0a682e3023a3f4a045c56b208611a40968f4b049e095c5ad405da55a016402e805301850176956805d053e016202ec05d1b7a4ab401780cb082a149c8e3845280bb4ab401780cb1afe372c6dd901d207201dc4328da9036237fc1d98415029a093c1718dfd02461a0c1418ad8809f0a7c008849c8093109c12d819f224218348df8576805f030404080c10092022c076802502621504012802f11aa0172017c02f009e0522060c049011603b4012801102f604a405b807921e203020bdc01103223baa0bad43f016d03b602480250302022c03180ed004a0044933856b0a7610541e38847108a146480f838881db022c0248181004a05d4031c12900b2018c0089267082a01e40bd82b9108a40e480f886508a60fbc97e917480c7004477580631c463bbc15c843501d90606024808b004a060401281950102065429d80770c4a38d20cac011032201e4060c0c11c41064600884e31c4506060948175810204c603b8e4a825300446c9405980220352024c0490146016201bd02f07f209848cd821708c628e409490db006e060c8744129842e002c33481d30b06177c17d406984c228e202cc049025252f40458059016e01a420680838e562fca034c069044a053454b807709d501a603b806880b30124041872b082a095c02c804d01d60aea041c15b025252f40414129811604a409f813082d70afc1f78208802f093c00b413fa91a04b2098d48d026240740a6824f108e40e428c886502d601dc09f416b819e05ec216413f849e3c54201947b1e2d04f6a46846904ae04c409ac24f16b504c603480771db504a61df948d011604a423485331852152c53241298092056c0458083004644ec17284430a7a0efca468257009a014408883fd006e04a42a581850e822e6459f8b4906ae2daa094c2110886008c29e829f02aa02cc01a8ff909de0dc2059c443004614f414f81551eaa064428983a708f6234a01bc3fd22760a7c0aa8037017e060c0c08175058e3ff42898c8701e5020e14f80828147045c02d4097a05e0fe4130919b042e0a7c0aa8a3907ce008c29e90db2276060c0c08175026e4c3c16383971ff9016e1308a3900a7064c1f340498116016c381818d00a6012446a872b0116100c2ab813e8093033c024809680a7033c39580530602)))) (q (q (ReplayFast.packedGroup 6 0x3ac0898d91011200e486d841b017246aa01cc0091bd2379c6db824f28c500be01791e7007100be017803d00c501ae004805b1e05018e0048f9700123ecc02d8e29035e3c4a02dc29f002100f6017802d007a410c0e1403d807a010614f904324cd00f63258595053e0f9c3478b14807300bc14f8031801200446d2402f801200bc01c8f970072184c00792791c963dec207803126c900e60048039007a3d8c91f81c2807b00246ea8039807249e400540398012371c0048de7006700242ca864b1af60f9c9b2884d10820f342b2856f1b6e098c7648153011e306c2c490bf23dd00be004802f1f2e00240178fb3005e192c2ca8032806321342b78030806700242348fb507ce15ac6009353180500c642083cc805f00b42139277001500b60048d7b0d4e379c6ea82790791003e0048de2801700240088ee88013002403f80090016032c004829f0022002c017801f00810026005800f001201f403b4009961e0022007c00b005e007c00780cf0149003e0058031005e007c6c292791ca5002e005807d0016003c01680cf0022011c169402d801601f4005807f005a003c00480cf002202dc1f2909308e2111c05480311442002c20b8433005e184c3f88607270a0b6c76a849509523da430b820716ae11743e287490a5a47b2016c00f019e0044005802f00fe02fa007c00b008e01646a480088017016c01680810016033c00880090066002c067800f1b9200e46e580110aa206346e2828d06a627449cd89e0807300b4007800b0102033c6e480cf24f60bca016c00f0016033c008843305b1003e01791e7001e020400580cf00220024016803387ca00f2016c00b019e00b46e5800f082214146e2402d8016079c017400f8016033c00881750011002e007805b0016056c070400b801610cc031800f801610cc01792790121002e005818f005d002e01792790016002400794bd0591003e017800900161504343842508223f8ca3b400b8062002c00880b30181002e0178009006249e4636808b1ae50026018802f003e01cc0048e83019e00447c680811e45002603980c30012033c03e8011005e007c03f8ef2801301cc018802f003e002473a80c3021605aa004c03100e600bc0618613005a00c4039802f003e030c004800b001e347c73e400b806200bc00f94b91c850026008802f084a00c4039801f197a184c3f880330192085c13194011e8600240058669217a086c0e9858522060b84858862903be113c99b806b007103260188073005e007c06184171c860a2481c88650192004403c802e819301cc018802f003e51e474540c3818601cc06480cb8102033c008802f003e479c6d740c98186033c039802f003e0292061c073006200bc00f8d8524f200440208e5280e701cc03f8073010201cc14f84330186018e0088062818701cc14f8011016e030c064844702b200ba064c031005e40f46b940c380e60a7c00880c3082200bc0f391e71b5236ac1d48d9e818701cc14f80110062016c6b940738822512c01780730022030c8f380fa818700c40088e23005e347c05fc1e71dd901ce2198031005e033c93c8073017e35cca148e28817f00bc93c80cf086602fc10b82630142024421980312852038a05fc02f24f2033c2198031012250a411a40918062146a039c073012200bc01880cf24f235cc20880b31c564c9443188412116159416840b3805e467405b40918062033c0179279016e19d420880b31c4101ce0178091042e098c0298073005d024605f80908167476481c886528264c9405940bf858a347c059c02f084a033c018805f233a39fa048c091005e49e40188675005e109420880cf086600c4162805f1cc2052c7224091805e49e401880cf0cea10446ba91d9207221949ff9413264a14746c38d7f07661a2439b80c9067d01de017801f00223bca018c0770061003e00880230886436c29e80bf001d00c60188057005e40f402c8091032600c2007d0db005e098c10b86130fe2417490c8137001e3fe41d38143058e03cc88240a18d124aba048c031005e40f402b80b700b2085c131938507ce01ce8979234806301dc039803080f3109402f4035830a2e9a018c05b00f200d4018805701c101e601a8031005e49e42088d9f1b5202dc21a85270292218c42091d9297a36aa018c435005e004493c8451005e004493c842500f21a1c018805f021d01e6017801124f2007c06d802f002249e4208842500be01e404880a10566037a050c41107523812048c4111bf20ed46ff4079805e004493c828a80c70b6402dd1e7005d00d602d843500ae00bc01a806305b249e404880790321024603c8eea80c7018c02d403580c600bc0089279182610d423483c920722194229851d03321a241d98c05006a09649574035806a03640594063a33a00ba02dc0b700c6016c008802f04b20044234802f0d0e089493c8409059e088c5ae8199041e30ac5d5818506be2aaa02dc06300ae016c008802f24f2007c64b808b805e004434382250c261fc412c8fee80d701749814063805e007c0089279082210d402b8063057e065c6f8406387ce015c031805b858a016a031c011060e15240179279003e3704171805b0a7e2e8202dc02f084a004493c808d00be0332017c02f255a016c14f80110659016e956802f00b6022c02d807d00d6016c956802f0122) (q (ReplayFast.packedGroup 6 0x160088029053e055400294b9000d004e0d4935a800f001c0618421021638fc8f2908d107e211411f884b203e4d948c080ed01b2110c06191e5108a407c8c080d9016e03dc02a811d019604e425783b30142152c970821100250156061805529a500160148005005903160d48382800b0304056864b08d215bc8f28847107e21143df884b10e64d94071802309f2065406291e5108a407c3f18847100a304c0d49181027e110c12c8607021a0b8c26f830b013606041fe8087000a04e487781b901d207d419d8339059e4abc3b081851ff90316056868902f6054c29a85c3091e164423883e30886153c6148a8b185902365828ac4805300a4005801102ed00a604684b51a9200a2046c059018a023425a8029022a031c25481130b5209340704115896a38fc01440e182120b8c12c8a66818b023425a80c50051031e084850f01e90316062932f03ee04b2062c24d07f5023625a80290192031c08984a9000e192c08493210d4a38fc423823f0b5248a44418607018a0234065875f01b21bac29487490f062a241ab877e818f001c08e841d079238fc41f8ff71096486c9b280d9233a03b205ac2530845025608a815b016a031c08082e3073a025454040c7822a02d40bf406b805601ac01640b5884e0bac36886d7287102563a2942a80d73d74035807523ce0562035cf5d251e01d406680ff203a4124305406380c600f601e8a9d012a01cca2d903d00f900f6213902f00ea00f4922811500d500f6928803d035603fa035d25101fd018e0318095012215bc0354063a3ce018a035c0bd02020b8ca4d83cc80c73d740ad814f00ea05641278ca080bf02f405a4039959e0d2c565402d805a003a01bc54327c100ce9bf90471b1d00b6015815b01aa00ac019802d20fe065420d8225017a0f2442287e304aa067c0e982e102020272019c02b005a03040198687084a02f408082e300c60272019c0c1032a15cc80e8847108a20143f1824f02d900b60ad802d01a9003642c88ad06720032016c037032602b40718033005900de0ad80d50072030403f80ad0ade00dc07184250882017c8ce817b02a604fc2a183a1024e1d243c188e111be210442e80c723b100de21280ad26ca214c3df805f02a643f2015c02b005206b401b94bd00d500de0948037011d01ae035814a806f004401b91e7029100de070841b079220fc422884b0fc63cec0a18037232a002426f8116835b003c014c02b0052062c7ae91e7025e05742fb864b286e06840644029805200aa004c009037906a600484bc829f00240a741a58012158a0d1c00927ed0676004858c82a700240a9419b8012507a0ccc0091f91065e0048dea832b00246f4419180123c2a0c7c00919a906360048cd8831700246d24181801236420bdc0091bd905d60048d5282d700246a04169801232ba042c0090109059e0048f4482bf00247de415d80123c220acc0091ee5055e0048f74829700247b6414980123ed20a3c0091f6505160048fb8828700247d8413f8012379209ec0091e0904ee0048fbe826f00247db413180123dba097c0091dd104b60048ec082570024786412980123c0a092c0091c29048e0048ec2823b0024751411780123af2087c0091d8d03fe0048eae81f700247b840f980123eea07ac0091e0d03ce0048f9881db002479b40e380123752070c0091f2d037e0048f6281b7002469640d980123d02066c0091e55032e0048f488193002476c40c380123cfa060c0091b6d02fe0048f46816f002467c40b38012371a056c0091bcd02a60048c82814b0024735409f8012389a04cc0091cc902560048e668123002471c408f8012398a045c009195502060048e5680ff00246bd407d801239a203bc0091cd901ce0048e48808300241718de90d4e15cc80e824f013100a60049043002235ec112918b0012410c6ea80291b6e00be08b8010805300248218029008237a2014c0092086004463f84250d0e0b8c031802f09be00a46c88ded022602b2031c7e3108a533c1e64041a50a1fac4228de50fc600be00482e309be027c6c8402b801200ac14f806b0062109c020904300a208fca3191e71e1100ae017802b00123db46f18f0324f200247d98fb5083615aca319285108e211428c87e32922002411f804d02220d8426f8ebc8057002401590431eba3ba201ec0091ee2518c7b9402b801200f46bd84411bce31f46408da51b8e192c01180850fae00ac8ce8de500c601cc6c884a9245237b40a987490a5201dc03e83cd0aca15bc6db821704c6436c8fa93c680fb14a43a48847107e211445c888310ba21cc88d86570f06124c1fa8597036613ea03bc4a9245234140af87652746314a039c0090112127c09593290fda1f8481c83cd0aca15bc6db821704c6436c0ed80b92421018e00480eb0226018c6c8800111761fb43f084df012a0b8c05c90db1b6d00ae0048023084a379c325826b00be46748f7802b20a237b40a98de5034a47446db8749227615bc37d8c5f02ba30f201ec009007a35ea031c00901d6044c6c88089025645fc45d403d801236946e380850fb200246f48de70ad6106c2fb8441008631f464083c91086211c28c87bf29221c0401e85490a9a37946f6815309361c8c2e18593106500f6004803d1bd2379c2b5841b0792211c28c94910e3a13845c69493007100f600480231bd2) (ReplayFast.packedGroup 6 0x2fa00cc01124f2065c9c280308013001c0008199003200240018007000204dc27c8299017e025c09d4019803200260038001033217fc0cb4007803e000c0048007003605240088c9d232a048a004c00300b6000c003801100424b94008815501a64654004810d002e327408e40098012030c08b805d20390086003802100062aa400840218042006c0038003002200a4034802307cd00a60018011000e00b48b991850506095c07593a717ea05e4861802880471114011853d04c2085ca0d8188805b001c01683ff000600440a3856b0506452412b83bf018611a409a402d800649dc0084021800e000c08891730021006e0038019a086000a003c003002200840ca8019001e000c00384f9018100660018011032a106c1e4883f1096006405688d501c63cec2739473027d00660ca841b079220fc42588470f7e000c008829f02b600042dc856b000e03041df860d0506093c04287d9105a006c1e8843b00323cec1eb84e707ce04fc23885911802152422483110cee33f426c84d7060e2fd41a8401b850615ac20d8cb30ad616e40fa81f922ca054c2e190e30bf21672003d2e50021000e00080030322183401b8003005a04a400f815d005e04bc00380c90ae640741228847107e146442586190256006c09985910b46139c0e14007800e000c017812f005a04a401b801f02ba107c10f82270aca019201bc003003e057407a802f025e00b40588128805f000c003802d02524b940648257003e057402680eb002d00b60018001032200b42138413003e00bc001815d027a03d420d88d5006d00be0168003003e057409e841b005e00de65881c2805f007c0ae8f5d0016106c0b18265019100b60008003000e0642015c4a903bd001e0018057003e062c71f80d48007000c015802d24f201d4003402b805600b600f800380ea000a009c547062a463a001c0130006001e0008156800700b400384270826004c0ac841b026214ac0168007017a32c492883c9170a037c07f884508e2111401188d5279a21cc1f180fb006e1964001402d802601bc059401380263d740034013802600ae0378001032d004e0038f5d00de02f402092e50181001e003814b00de001c05981590a6e041c3958017144603342b2856b232e03ea003c001000e04dc0a480bd0836040477292e50011001e0008007005a0662003c02d23ca21143f1806125ca059a000c013000200bc02b8007007e00aa003c00723ce00bc0008013025e0e040ae403f80e204ba017c00723ce01d40008159000e00bc00084b5008e015c03580630c960682017c001005a052a003c0010026015c06a4001800e01bc003805706d2001c0238057000200bc1318013042e10746c783c905c220fc422884b0fc64d940e18859010e042404d402f800e008602b8e3e800f00840518006805b14dc0414007804200bc9c28021005e098c02b802d0026062c054829f02aa03c40c0800d00ae00b405684b50c96038c1f38f430b2a001a017c057005a004c0c58537032a0084083872b292a288a010c03f0086008401792790a6e020c0b34043807e015c03580c324f205340a4403f8182015c01684b50002004c23480bd020600ee08f82e3143a4d9c542402f820602f420c82e31dc900a6a46872b1445008693c8013019213e40ae4013802200a40098021005e056c02b804700020bbc828827f04fa0a7c0aa826302d6085c9c29441007500be0088021096a004c014815b00ae49e4000813f04c6147c10b93850142054c07e854f08d230b2010c15b00ae00ac0238001002600a402a801104c6085c05080fd008600840a394dd0a9e051423491a88043010c008815b00ae00ac02380010c9601540098263042e028407e80290042008c86d80b906d246940178183030e05f41639389007e1d24375808c807f10741e484c9108a043c3f192131e9900be0088263042e0284325802f0a521d243758c5327122dfa017c0110046436c05c8263042e02848be8175099200340874021884a00448be8263042e0c34325844f28020da41f38f43004219a401f821b0b0a18a401781df01b642c2021c0130022056c02b802b008e0004131821700aa107401480f9079220fc422884b0fc64d9407980232429004e02b815b015e011c01580290022004c8cd846301d6068c021815f0246147c52340438832110402185f70e560fda009c011015e015c0ad8012815f1a9c0ad80570052010c057813f0056065428f85f70e562b72057ce3f002100a602b815b005202bc04bc097002102be0ad80570052004493c8013808e00ac8ca810d015e005c009811c815f32740914061821a0dfa00dc01f003500be2dc820480530004017802880ab16e41b48010808b004410b836907ce500471f8b110042098c05085b501fa300c2df8c06805300a400040318022064c0088255033e085c1f38e3f225e4862014c0110326004410b83e7015d004e2fb84410089001e2348c02800b07548ea81d88003001401480c9088204a40c5810b0842063c0c68013023e093417187cd0f8a1f246b18805105e1f443f0813d0432031426f809b0176185c0438001095e039c877833502420db49bd80610e522c62002c011000a352400280290062001c0164035898a0fac25f40078182089427c8195035211a417182590d0e102411182cf041e05ec54285350069))) (q (ReplayFast.packedGroup 5 0x6941b7401f9dc613940158067092a013a00dc003255a002412380cf0022042403d80c904ba29b200bc07b0013000400180cf255a005c0008003019e003c00180cf02624ab43038013016610740058425003603fc01584470011006e00180cf02c2002a00bc1e7001d004e11e8002801b00040148002800f006c0664003801a004406a8001001a0044001808f000e004c09280010122027c03980bd0129004e000800d0022027c00380ef012202f4171808901261f8c4228001000e02448f3901d00f9001e000800d0006023c00381a10002001c10f8003011e0034008809f003e235403e80810836005c150850500ee04940098098800f0004001808f001a004404f80bd00e60e7401e80a5003e01f4124804904b628b40368b4a800700040018091000212d4003801f09f201f2001c001096a001c306801f00fa0034008809f0a6e01cc45f83350492041c001882f21d621fc455821c802f00040068011013e0404393807304920e8c11385650c3e22ac87582e706dd0036000801700fe0da400080210122005c03f800d083a476442487cf020a4d6a010c001004201f400f800d04c6008c003949300f20bb40198077033a03441d080bd1461008e000802100fa007c83f80068043000401680178002005c048927900fa13e47ae808e802f000454e808f24f201f4395919b042e00340ad802302350036000809f002e0244006807f2086118c010400d8002352400b8091042e38fc029800c802f000404f8001005e01f4000927900fe107426e87c92072005a017c02f000213e4047402f8002410c016c5ff00fd00960128136805300748858006804b00940a58001019e023a012c001053e192c00740239f26089c88380d70daa287c8348bb90cb9005e20e91d906d100361318b772469001e006800f000e023c086927900fa1cac00b809123ca32744228125203e118c01a8537013d0036003807f0046003404f80bd08d2003c047807f0216047c50e80d1011e01fc085803b012100360038469001e17fc03e808b02d252e40489421001a0112011c0070043023c64e8124801f003c0038073011e0294008809f0a6e479c03e82f1219e4ec2007c059000f033c0088007218204a40a5807b001d001e0088006803701ec06040098a0a037a003c025000e00248f380b2801300248f3839d020e047c05e8469003328740368a948013001c8f3818a800f1084023811f001204bc00380df0a0a04c464e885b01fd001e097819b000d0026123807b003a458c6b187c5027a3fdc0a09298800f03c407f928d147e04c2001c39d0e560daa000c00700020024001801124f2065c02b80192972) (q (ReplayFast.packedGroup 4 0x33c00140018012001c001800d003a00040cf825d002a455c002400da55a000a003c003019e004c0034009801a056c0018001019e00249479309084e134c26d8051004e08bc0d380011946000c0ad800f03ba05c40b7801705c628bc87a80a724b5005e0ee816502e200e4569400f803a054406e82310029002600180cf0012003c05980190fc61f2c20e93fc801f069c00180cf001e09a40f38001194600241ce810105c602f404e87e50fbe1f844178ff70ff60d9c19a807b027e14ac94081730302048425488cd01ca4e6c07184d30725003e0d380011946000c0678009002e041400d800f016a1f243f08018803704140d38ca303ce01ec09882e30a56299c2698b3c803302f4255400f82b6003c0ac40178012056c059800f85c6017c1ce806d1671002612682410165000600191930002000c067800f003203ac0098003019e004400e81190952002400b92ad03ce0b6c09f844701c6006c06082e3017a14ac23b87e70139005e00b80098026000c0678011003203ac00481c90315006e0cf80aa8033000c06780110026006c0c58009073a040405e8018803700241238109083a012c3e4903900364794012401b80064ab4303801b0012091c084841d00961f147fb87cd105e10941238003019e0044084801d00f60b8c00f871d0e6e) (ReplayFast.packedGroup 1 0xd23ce000c002800080070cdc00140018002062a001c0010006002a002c0110007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36512 : (runProg 6 (evenMask 217) (s36512,get4 s36512 0) p36512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h30 h34 h36 h44 h56 h66 h68 h74 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36512 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1011,Z4684,Z1011,Z1011⟩,⟨(R u101 Z1894 101),(R (R Z5755 u36 36) u42 42),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),Z7031,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z373 8),Z3749,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1177 85),Z5116,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2220 u108 108),(R Z6071 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2892,Z7167,Z2892,Z2892⟩⟩,⟨⟨(R u30 (R u10 Z683 10) 30),Z4136,(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,⟨(R u91 Z1385 91),Z5356,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,Z6390,Z2412,Z2412⟩,⟨(R u57 Z3111 57),Z7460,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z815,(R Z4432 u36 36),Z815,Z815⟩,⟨(R u27 Z1570 27),(R Z5573 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,Z6897,Z2580,Z2580⟩,⟨(R Z3288 u56 56),Z7677,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3572,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1032 68),Z4923,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1914 37),(R (R Z5785 u36 36) u56 56),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2776 u56 56),Z7068,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3795,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,(R (R Z5153 u36 36) u56 56),Z1202,Z1202⟩,⟨(R u37 Z2296 37),Z6114,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2934 121),Z7308,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5397,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z6485,Z2437,Z2437⟩,⟨(R u30 Z3167 30),Z7483,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4500 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1622 30),(R Z5610 u36 36),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2623,Z6934,Z2623,Z2623⟩,⟨Z3304,Z7782,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3633,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1106 30),(R Z5043 u56 56),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1974 37),(R Z5824 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2801,Z7092,Z2801,Z2801⟩⟩,⟨⟨(R u68 Z608 68),Z3837,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1240,(R Z5188 u56 56),Z1240,Z1240⟩,⟨Z2353,Z6246,Z2353,Z2353⟩,⟨(R u57 Z2951 57),(R Z7373 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z759,Z4284,Z759,Z759⟩,⟨(R u30 Z1502 30),(R Z5439 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u44 Z2453 44),(R Z6612 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3208 u94 94),(R Z7541 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z911,(R Z4564 u36 36),Z911,Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5656,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z6957,Z2662,Z2662⟩,⟨Z3339,(R Z7811 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z326,Z3689,Z326,Z326⟩,⟨Z1133,Z5082,Z1133,Z1133⟩,⟨(R u121 Z2106 121),Z5862,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,Z7144,Z2839,Z2839⟩⟩,⟨⟨(R Z665 u69 69),Z3888,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨Z2378,Z6334,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7408,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z782 8),(R Z4356 u56 56),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1518 30),(R Z5479 u42 42),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2529 121),Z6672,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,Z7564,Z3259,Z3259⟩⟩,⟨⟨(R u27 Z951 27),Z4621,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1815,(R (R Z5721 u42 42) u56 56),Z1815,Z1815⟩,⟨Z2686,Z7008,Z2686,Z2686⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u4 4),Z4700,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1899 101),(R (R Z5759 u36 36) u42 42),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z7035,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3754,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1182,Z5126,Z1182,Z1182⟩,⟨(R u44 Z2230 44),Z6084,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2900,Z7171,Z2900,Z2900⟩⟩,⟨⟨(R u30 (R u10 Z688 10) 30),(R Z4152 u36 36),(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,⟨(R u91 Z1390 91),Z5367,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,Z6398,Z2420,Z2420⟩,⟨(R u57 Z3123 57),(R Z7465 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4448,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),Z5587,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2590 u98 98),Z6917,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3292,Z7681,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,Z4953,Z1037,Z1037⟩,⟨(R u101 Z1941 101),(R Z5796 u42 42),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2780,Z7076,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z546 91),Z3813,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1209 8),(R Z5159 u42 42),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2311 101),(R Z6137 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2938 121),Z7316,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R u91 Z1425 91),(R Z5412 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z6492,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u30 Z3174 30),Z7503,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z887,(R Z4516 u36 36),Z887,Z887⟩,⟨Z1641,(R Z5619 u42 42),Z1641,Z1641⟩,⟨Z2632,Z6941,Z2632,Z2632⟩,⟨Z3308,Z7788,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3641,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1110 30),(R Z5064 u42 42),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1998 101),(R Z5843 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2805,(R Z7110 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,⟨(R Z1250 u72 72),Z5233,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2359,Z6294,Z2359,Z2359⟩,⟨(R u121 Z2975 121),Z7383,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,(R Z4300 u56 56),Z765,Z765⟩,⟨(R u30 Z1506 30),Z5458,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,(R Z6620 u104 104),Z2465,Z2465⟩,⟨Z3219,(R Z7545 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z918,(R Z4580 u36 36),Z918,Z918⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u42 42),(R Z5673 u42 42),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u42 42),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u42 42)⟩,⟨Z2674,Z6976,Z2674,Z2674⟩,⟨Z3375,(R Z7815 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3694,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1147 u94 94),Z5090,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5871 u56 56),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2847,(R Z7149 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z670 u69 69),Z4056,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1357 u74 74),Z5314,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2382,Z6341,Z2382,Z2382⟩,⟨Z3052,(R Z7426 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u8 Z791 8),Z4380,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1523 30),Z5496,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u34 Z2551 34),Z6701,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3264,Z7657,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z973 91),(R Z4636 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1873 37),Z5735,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2690,(R Z7013 u104 104),Z2690,Z2690⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1021 68),(R Z4716 u56 56),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 (R u34 Z1906 34) 37),(R Z5768 u36 36),(R u37 (R u34 Z1906 34) 37),(R u37 (R u34 Z1906 34) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7056,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z471 10),Z3776,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1187 85),(R Z5134 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z6092,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨(R Z2909 u104 104),Z7298,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z699,Z4168,Z699,Z699⟩,⟨Z1394,(R (R Z5373 u36 36) u42 42),Z1394,Z1394⟩,⟨Z2429,(R Z6464 u104 104),Z2429,Z2429⟩,⟨(R u121 Z3138 121),Z7475,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4464,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5594 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R Z6924 u104 104),Z2594,Z2594⟩,⟨Z3296,Z7685,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3604,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u85 Z1073 85),Z5009,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1960 37),(R (R Z5803 u42 42) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,Z7080,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z555 91),Z3818,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1223 u56 56),(R Z5164 u42 42),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2320 101),Z6146,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2942 121),Z7337,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z749,Z4252,Z749,Z749⟩,⟨(R u91 Z1429 91),Z5417,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,Z6580,Z2445,Z2445⟩,⟨Z3192,Z7508,Z3192,Z3192⟩⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨Z1651,Z5625,Z1651,Z1651⟩,⟨Z2642,Z6945,Z2642,Z2642⟩,⟨Z3312,(R Z7803 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3647,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1114,(R Z5069 u56 56),Z1114,Z1114⟩,⟨(R u8 Z2020 8),Z5850,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2827 u56 56),Z7115,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z643,Z3864,Z643,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5249 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,Z6314,Z2367,Z2367⟩,⟨(R u121 Z2979 121),Z7391,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4320,Z772,Z772⟩,⟨(R u30 Z1510 30),(R Z5468 u36 36),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6626 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3240,Z7555,Z3240,Z3240⟩⟩,⟨⟨Z927,(R Z4593 u42 42),Z927,Z927⟩,⟨Z1765,(R Z5678 u42 42),Z1765,Z1765⟩,⟨Z2678,Z6980,Z2678,Z2678⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3727,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨Z2855,Z7159,Z2855,Z2855⟩⟩,⟨⟨Z675,(R Z4088 u42 42),Z675,Z675⟩,⟨(R u27 Z1377 27),Z5340,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2390,Z6354,Z2390,Z2390⟩,⟨Z3096,Z7431,Z3096,Z3096⟩⟩,⟨⟨(R u8 Z797 8),Z4396,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R u34 Z2558 34),Z6885,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3270,(R Z7663 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z982 91),Z4656,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5741,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2695,Z7023,Z2695,Z2695⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1028,Z4732,Z1028,Z1028⟩,⟨(R u37 (R u34 Z1910 34) 37),(R (R Z5779 u36 36) u56 56),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨Z2762,Z7064,Z2762,Z2762⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u42 42),Z3787,(R (R u10 (R Z483 u2 2) 10) u42 42),(R (R u10 (R Z483 u2 2) 10) u42 42)⟩,⟨Z1193,Z5143,Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6098,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),Z7303,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4184,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1400 27),(R Z5383 u42 42),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,Z6478,Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z7479,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4480 u42 42),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5602,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2606,Z6929,Z2606,Z2606⟩,⟨Z3300,(R Z7771 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3617,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5023 u42 42),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R (R Z5812 u42 42) u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2796,(R Z7087 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨Z1232,(R Z5174 u56 56),Z1232,Z1232⟩,⟨Z2339,Z6161,Z2339,Z2339⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z754,Z4268,Z754,Z754⟩,⟨(R u85 Z1487 85),Z5432,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2449,(R Z6606 u104 104),Z2449,Z2449⟩,⟨Z3201,Z7533,Z3201,Z3201⟩⟩,⟨⟨(R Z907 u2 2),Z4548,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R Z1655 u94 94),(R Z5639 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z6953,Z2647,Z2647⟩,⟨Z3316,(R Z7807 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3665,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u85 Z1125 85),Z5075,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),(R Z5857 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2833,Z7139,Z2833,Z2833⟩⟩,⟨⟨Z648,Z3880,Z648,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5281 u42 42) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2373,(R Z6319 u104 104),Z2373,Z2373⟩,⟨Z2998,(R Z7403 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z776,(R Z4336 u42 42),Z776,Z776⟩,⟨(R u30 Z1514 30),(R Z5474 u42 42),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u57 Z2490 57),Z6662,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,Z7559,Z3251,Z3251⟩⟩,⟨⟨(R Z934 u66 66),(R (R Z4608 u42 42) u56 56),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5694 u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2682,Z7004,Z2682,Z2682⟩,⟨Z3394,Z7839,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3743,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1173,Z5109,Z1173,Z1173⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨Z2886,Z7163,Z2886,Z2886⟩⟩,⟨⟨(R u30 Z679 30),Z4120,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1381 91),Z5349,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,(R Z6372 u104 104),Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z7455,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z807,Z4416,Z807,Z807⟩,⟨(R u27 Z1560 27),(R Z5553 u42 42),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,Z6892,Z2568,Z2568⟩,⟨Z3277,Z7673,Z3277,Z3277⟩⟩,⟨⟨Z993,Z4672,Z993,Z993⟩,⟨(R u101 Z1889 101),(R Z5748 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2706 37),Z7027,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1012 u4 4),Z4688,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1895 101),(R (R Z5756 u36 36) u42 42),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),Z7032,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3750,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u85 Z1178 85),(R Z5117 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2221 u108 108),(R Z6072 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2894,Z7168,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z684 10),Z4140,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1387 91),Z5360,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z6392,Z2414,Z2414⟩,⟨(R u57 Z3112 57),(R Z7462 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z816,(R Z4436 u42 42),Z816,Z816⟩,⟨(R u27 Z1571 27),Z5575,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,Z6898,Z2582,Z2582⟩,⟨(R Z3289 u56 56),Z7678,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3574,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1033,Z4935,Z1033,Z1033⟩,⟨(R u37 Z1915 37),(R Z5789 u42 42),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2777 u56 56),Z7070,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1204 8),(R Z5155 u36 36),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2304 101),Z6122,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2935 121),(R Z7312 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,(R Z4216 u36 36),Z726,Z726⟩,⟨(R u91 Z1422 91),Z5401,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z6486,Z2438,Z2438⟩,⟨Z3169,Z7484,Z3169,Z3169⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4504,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1626,(R Z5611 u36 36),Z1626,Z1626⟩,⟨Z2626,Z6937,Z2626,Z2626⟩,⟨Z3305,Z7784,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3635,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,(R Z5047 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1995 101),Z5826,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2802,Z7093,Z2802,Z2802⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3839,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1242,(R Z5189 u56 56),Z1242,Z1242⟩,⟨(R Z2354 u42 42),(R Z6262 u104 104),(R Z2354 u42 42),(R Z2354 u42 42)⟩,⟨(R u57 Z2953 57),(R Z7374 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,Z4288,Z760,Z760⟩,⟨(R u30 Z1503 30),Z5441,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u44 Z2454 44),(R Z6614 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3209 u94 94),(R Z7542 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z913,(R Z4568 u36 36),Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5659 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6958,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3341,(R Z7812 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z343,Z3690,Z343,Z343⟩,⟨Z1134,(R Z5084 u56 56),Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R Z5863 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2840,(R Z7146 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z666 u69 69),Z3891,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 (R u10 Z1324 10) 30),Z5301,(R u30 (R u10 Z1324 10) 30),(R u30 (R u10 Z1324 10) 30)⟩,⟨Z2379,Z6336,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7409,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4360,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1519 30),Z5488,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2537,Z6680,Z2537,Z2537⟩,⟨Z3260,(R Z7652 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u27 Z954 27),Z4624,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,(R Z5723 u42 42),Z1817,Z1817⟩,⟨Z2687,(R Z7010 u104 104),Z2687,Z2687⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z4704,Z1016,Z1016⟩,⟨(R u101 Z1901 101),(R Z5761 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7036,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3755,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5127,Z1183,Z1183⟩,⟨(R u44 Z2233 44),Z6086,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2903,Z7172,Z2903,Z2903⟩⟩,⟨⟨(R u10 Z689 10),(R Z4156 u42 42),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1391 91),Z5368,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,Z6458,Z2421,Z2421⟩,⟨(R u121 Z3132 121),(R Z7466 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4452,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),(R Z5588 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2591 u98 98),Z6918,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3293,Z7682,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),(R Z4957 u42 42),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z5798 u42 42) u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2781,Z7077,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z548 91),Z3814,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1213 8),(R (R Z5161 u42 42) u56 56),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2313 101),(R Z6138 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2939 121),Z7319,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4236,Z739,Z739⟩,⟨(R u91 Z1426 91),(R Z5413 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),(R Z6570 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u30 Z3178 30),(R Z7504 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z892,(R Z4520 u42 42),Z892,Z892⟩,⟨Z1642,(R (R Z5621 u42 42) u56 56),Z1642,Z1642⟩,⟨Z2636,Z6942,Z2636,Z2636⟩,⟨Z3309,Z7789,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3642,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1111,Z5065,Z1111,Z1111⟩,⟨(R u101 Z1999 101),(R Z5847 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,Z7112,Z2806,Z2806⟩⟩,⟨⟨Z639,Z3860,Z639,Z639⟩,⟨(R Z1251 u72 72),Z5236,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2361,Z6296,Z2361,Z2361⟩,⟨(R u121 Z2976 121),Z7385,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4304,Z768,Z768⟩,⟨(R u30 Z1507 30),(R Z5460 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2471,(R Z6621 u104 104),Z2471,Z2471⟩,⟨Z3233,Z7552,Z3233,Z3233⟩⟩,⟨⟨Z920,(R Z4584 u36 36),Z920,Z920⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36),(R Z5674 u42 42),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36)⟩,⟨Z2675,Z6977,Z2675,Z2675⟩,⟨Z3376,(R Z7816 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3697,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6030,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2850,(R Z7150 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,⟨(R (R Z1358 u74 74) u94 94),Z5315,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2385,Z6342,Z2385,Z2385⟩,⟨(R u44 Z3069 44),Z7428,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4384 u36 36),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1524 30),Z5497,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u34 Z2553 34),Z6702,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3265,Z7659,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z977 91),Z4640,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1875 37),Z5736,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2691,(R Z7014 u104 104),Z2691,Z2691⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1025 68),(R Z4720 u56 56),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1907 37),(R Z5774 u36 36),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2753,Z7059,Z2753,Z2753⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3780,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u85 Z1188 85),Z5136,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z6093,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨(R Z2910 u104 104),(R Z7299 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z701,Z4172,Z701,Z701⟩,⟨(R u27 Z1396 27),(R Z5376 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,Z6470,Z2430,Z2430⟩,⟨(R u121 Z3142 121),Z7476,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4468,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),Z5596,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2595,Z6926,Z2595,Z2595⟩,⟨Z3297,Z7686,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3613,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u85 Z1075 85),Z5010,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1961 37),(R Z5805 u42 42),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,Z7081,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5165,Z1228,Z1228⟩,⟨(R u101 Z2322 101),Z6154,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2943 121),Z7338,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,Z4256,Z751,Z751⟩,⟨(R u91 Z1430 91),(R Z5421 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),Z6590,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3195,Z7509,Z3195,Z3195⟩⟩,⟨⟨Z901,Z4536,Z901,Z901⟩,⟨Z1652,(R Z5628 u56 56),Z1652,Z1652⟩,⟨Z2644,Z6947,Z2644,Z2644⟩,⟨Z3313,(R Z7804 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3649,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u30 Z1115 30),Z5070,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2032 u36 36) u56 56),Z5851,(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨(R Z2829 u56 56),Z7116,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z644,Z3866,Z644,Z644⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5266,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,Z6316,Z2368,Z2368⟩,⟨(R u121 Z2980 121),Z7394,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4324,Z773,Z773⟩,⟨(R u30 Z1511 30),(R (R Z5469 u36 36) u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2485 u104 104),(R Z6628 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3245,Z7556,Z3245,Z3245⟩⟩,⟨⟨(R Z930 u66 66),(R Z4596 u42 42),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1782,(R Z5679 u42 42),Z1782,Z1782⟩,⟨Z2679,Z6981,Z2679,Z2679⟩,⟨Z3384,Z7835,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3729,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1169 u21 21),Z5099,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2171 44),Z6046,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2856,Z7160,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z676 10),Z4096,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1378 91),Z5341,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z6355,Z2392,Z2392⟩,⟨(R Z3099 u108 108),Z7432,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z800,Z4404,Z800,Z800⟩,⟨(R u27 Z1554 27),(R Z5512 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2560 34),Z6886,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3271,(R Z7664 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z985,(R Z4660 u56 56),Z985,Z985⟩,⟨(R u37 Z1881 37),(R Z5743 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2699,Z7024,Z2699,Z2699⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u68 Z1029 68),Z4908,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u34 Z1911 34) 37),(R Z5780 u36 36),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨Z2771,Z7065,Z2771,Z2771⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u42 42),Z3789,(R (R u10 (R Z484 u2 2) 10) u42 42),(R (R u10 (R Z484 u2 2) 10) u42 42)⟩,⟨Z1194,(R Z5144 u56 56),Z1194,Z1194⟩,⟨(R u37 Z2287 37),Z6100,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2931 121),Z7304,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4188,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1401 27),(R Z5384 u42 42),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,Z6480,Z2434,Z2434⟩,⟨Z3155,Z7480,Z3155,Z3155⟩⟩,⟨⟨(R Z852 u21 21),Z4488,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,(R Z5604 u56 56),Z1606,Z1606⟩,⟨Z2616,Z6930,Z2616,Z2616⟩,⟨Z3301,(R Z7773 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3619,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5026 u42 42),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z5814 u42 42),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,Z7089,Z2797,Z2797⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3830,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1234,Z5177,Z1234,Z1234⟩,⟨(R Z2350 u42 42),Z6162,(R Z2350 u42 42),(R Z2350 u42 42)⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u85 Z1493 85),(R Z5434 u42 42),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2450,(R Z6607 u104 104),Z2450,Z2450⟩,⟨Z3205,Z7535,Z3205,Z3205⟩⟩,⟨⟨(R Z908 u2 2),Z4552,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1656 u94 94),Z5641,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2649,Z6954,Z2649,Z2649⟩,⟨Z3317,(R Z7808 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3666,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1127 85),Z5076,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2096 121),(R Z5858 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,Z7140,Z2834,Z2834⟩⟩,⟨⟨Z650,Z3881,Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5283 u42 42),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2374,(R Z6320 u104 104),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7405,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4344,Z777,Z777⟩,⟨(R u30 Z1515 30),(R Z5475 u42 42),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2499 57),Z6665,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3252,Z7561,Z3252,Z3252⟩⟩,⟨⟨(R Z935 u66 66),(R Z4612 u42 42),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1799,(R Z5703 u56 56),Z1799,Z1799⟩,⟨Z2683,Z7005,Z2683,Z2683⟩,⟨Z3395,Z7841,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3745,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1174 u21 21),(R Z5111 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2214,Z6068,Z2214,Z2214⟩,⟨Z2887,Z7164,Z2887,Z2887⟩⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,⟨(R u91 Z1382 91),Z5350,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z6378,Z2406,Z2406⟩,⟨(R Z3103 u108 108),Z7456,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z809,Z4420,Z809,Z809⟩,⟨(R u27 Z1564 27),(R (R Z5555 u42 42) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,(R Z6893 u104 104),Z2571,Z2571⟩,⟨Z3280,Z7674,Z3280,Z3280⟩⟩,⟨⟨Z1000,Z4676,Z1000,Z1000⟩,⟨(R u101 Z1890 101),(R Z5749 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2708 37),Z7028,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1013 u4 4),Z4692,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1896 101),(R (R (R Z5757 u36 36) u42 42) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),Z7033,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3752,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1180,(R Z5118 u42 42),Z1180,Z1180⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨Z2896,Z7169,Z2896,Z2896⟩⟩,⟨⟨(R u30 Z685 30),Z4144,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1388 91),Z5361,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6393,Z2415,Z2415⟩,⟨(R u57 Z3117 57),(R Z7463 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z819,Z4440,Z819,Z819⟩,⟨(R u27 Z1572 27),(R Z5577 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,Z6899,Z2585,Z2585⟩,⟨(R Z3290 u56 56),Z7679,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1034 68),Z4939,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1939 101),(R Z5790 u42 42),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2778,Z7073,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z541 91),Z3810,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,(R Z5157 u42 42),Z1206,Z1206⟩,⟨(R u101 Z2307 101),Z6124,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2936 121),Z7314,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z728,(R Z4220 u42 42),Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z5404 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z6488,Z2439,Z2439⟩,⟨Z3172,Z7486,Z3172,Z3172⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4508,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1631,(R Z5615 u36 36),Z1631,Z1631⟩,⟨Z2627,(R Z6938 u104 104),Z2627,Z2627⟩,⟨Z3306,Z7785,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3637,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,(R Z5053 u56 56),Z1108,Z1108⟩,⟨(R u101 Z1996 101),(R Z5839 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2803,Z7094,Z2803,Z2803⟩⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨Z1245,Z5191,Z1245,Z1245⟩,⟨(R Z2355 u42 42),Z6284,(R Z2355 u42 42),(R Z2355 u42 42)⟩,⟨(R u121 Z2973 121),(R Z7375 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨(R u30 Z1504 30),Z5443,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2455,(R Z6616 u104 104),Z2455,Z2455⟩,⟨(R Z3210 u94 94),(R Z7543 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z914,(R Z4572 u36 36),Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6973,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3372,(R Z7813 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3691,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1137,Z5086,Z1137,Z1137⟩,⟨Z2112,(R Z5869 u56 56),Z2112,Z2112⟩,⟨Z2841,(R Z7147 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z668 u69 69),Z3922,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z5303 u56 56),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2380,Z6338,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7410,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4364,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1520 30),Z5494,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2541,Z6682,Z2541,Z2541⟩,⟨Z3262,Z7654,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z967 91),Z4628,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1854 68),Z5730,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2688,(R Z7011 u104 104),Z2688,Z2688⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1018 68),Z4708,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5763 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7053,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1184,(R Z5128 u36 36),Z1184,Z1184⟩,⟨(R u44 Z2242 44),Z6088,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2906 u104 104),Z7293,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u30 (R u10 Z690 10) 30),Z4160,(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,⟨(R u91 Z1392 91),Z5370,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6460,Z2424,Z2424⟩,⟨(R u121 Z3136 121),(R Z7467 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z826,(R Z4456 u56 56),Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z5589 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),Z6920,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3294,Z7683,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),(R Z4962 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1958,(R Z5799 u42 42),Z1958,Z1958⟩,⟨Z2788,Z7078,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1215 8),(R Z5162 u42 42),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2316 101),(R Z6139 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2940 121),Z7334,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z740,(R Z4240 u56 56),Z740,Z740⟩,⟨(R u91 Z1427 91),(R Z5414 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R Z6572 u104 104),Z2443,Z2443⟩,⟨Z3186,Z7506,Z3186,Z3186⟩⟩,⟨⟨Z894,Z4524,Z894,Z894⟩,⟨Z1649,(R Z5623 u42 42),Z1649,Z1649⟩,⟨Z2639,Z6943,Z2639,Z2639⟩,⟨Z3310,Z7794,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3644,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1112 30),Z5066,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z2000 101),(R Z5848 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2817,Z7113,Z2817,Z2817⟩⟩,⟨⟨Z640,Z3861,Z640,Z640⟩,⟨(R Z1252 u72 72),(R Z5243 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2362,Z6302,Z2362,Z2362⟩,⟨(R u121 Z2977 121),Z7389,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4308,Z770,Z770⟩,⟨(R u30 Z1508 30),Z5462,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2477,(R Z6622 u104 104),Z2477,Z2477⟩,⟨Z3234,Z7553,Z3234,Z3234⟩⟩,⟨⟨Z922,(R Z4588 u36 36),Z922,Z922⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36) u42 42),(R (R Z5676 u42 42) u56 56),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36) u42 42),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36) u42 42)⟩,⟨Z2676,Z6978,Z2676,Z2676⟩,⟨Z3378,(R Z7817 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3699,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1155,(R Z5093 u42 42),Z1155,Z1155⟩,⟨(R (R Z2168 u74 74) u98 98),Z6032,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2853,(R Z7151 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z672 10),Z4068,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1364 27),Z5316,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,Z6344,Z2388,Z2388⟩,⟨Z3074,Z7429,Z3074,Z3074⟩⟩,⟨⟨(R u8 Z794 8),(R Z4388 u42 42),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1525 30),(R Z5504 u56 56),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2554,Z6704,Z2554,Z2554⟩,⟨Z3267,(R Z7661 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z979 91),Z4644,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1876 37),Z5737,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2692,(R Z7015 u104 104),Z2692,Z2692⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3539,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1026,Z4724,Z1026,Z1026⟩,⟨(R u37 Z1908 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2758,(R Z7060 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u42 42),Z3784,(R (R u10 (R Z481 u2 2) 10) u42 42),(R (R u10 (R Z481 u2 2) 10) u42 42)⟩,⟨(R u85 Z1189 85),(R Z5139 u42 42),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2276,Z6094,Z2276,Z2276⟩,⟨(R Z2911 u104 104),Z7301,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z706,(R Z4176 u56 56),Z706,Z706⟩,⟨(R u27 Z1398 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,Z6474,Z2431,Z2431⟩,⟨(R u121 Z3143 121),Z7477,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z5599 u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,Z6927,Z2600,Z2600⟩,⟨Z3298,Z7687,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3614,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5021 u42 42),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R Z5809 u42 42),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2794,Z7083,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),Z3821,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,(R Z5168 u56 56),Z1229,Z1229⟩,⟨Z2329,Z6156,Z2329,Z2329⟩,⟨(R u121 Z2944 121),Z7340,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z752,Z4260,Z752,Z752⟩,⟨Z1447,(R Z5422 u42 42),Z1447,Z1447⟩,⟨(R u44 Z2447 44),Z6592,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3196,Z7510,Z3196,Z3196⟩⟩,⟨⟨(R Z904 u2 2),(R Z4540 u56 56),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1653 u94 94),Z5636,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2645,Z6950,Z2645,Z2645⟩,⟨Z3314,(R Z7805 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3661,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1122 85),Z5072,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2076 57),Z5852,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2830 u56 56),Z7117,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z645,Z3868,Z645,Z645⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5273 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,(R Z6317 u104 104),Z2371,Z2371⟩,⟨(R u121 Z2981 121),Z7399,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4328,Z774,Z774⟩,⟨(R u30 Z1512 30),(R Z5470 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6656,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3246,Z7557,Z3246,Z3246⟩⟩,⟨⟨(R Z932 u66 66),(R Z4600 u42 42),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5689 u56 56),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2680,(R Z7001 u104 104),Z2680,Z2680⟩,⟨Z3386,Z7836,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3732,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1170 u21 21),Z5100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2172 44),Z6054,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2857,Z7161,Z2857,Z2857⟩⟩,⟨⟨(R u30 (R u10 Z677 10) 30),(R Z4108 u56 56),(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,⟨(R u91 Z1379 91),Z5345,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3100,Z7433,Z3100,Z3100⟩⟩,⟨⟨Z804,(R Z4408 u56 56),Z804,Z804⟩,⟨(R u27 Z1558 27),(R Z5545 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2561 34),Z6887,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3274,(R Z7665 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z989,Z4664,Z989,Z989⟩,⟨(R u37 Z1885 37),Z5745,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,Z7025,Z2700,Z2700⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1030,(R Z4912 u42 42),Z1030,Z1030⟩,⟨(R u37 (R u34 Z1912 34) 37),(R (R Z5783 u36 36) u56 56),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R Z2774 u56 56),Z7066,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u42 42),Z3792,(R (R u10 (R Z485 u2 2) 10) u42 42),(R (R u10 (R Z485 u2 2) 10) u42 42)⟩,⟨Z1199,Z5146,Z1199,Z1199⟩,⟨(R u37 Z2290 37),Z6110,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2932 121),Z7305,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4192,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1403 27),(R Z5387 u42 42),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,Z6482,Z2435,Z2435⟩,⟨Z3158,Z7481,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z859 65),Z4492,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1620 30),Z5606,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2620,Z6931,Z2620,Z2620⟩,⟨Z3302,(R Z7774 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3620,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5027 u42 42),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z5815 u42 42),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2798,Z7090,Z2798,Z2798⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3833,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1236,(R Z5183 u56 56),Z1236,Z1236⟩,⟨(R Z2351 u42 42),Z6164,(R Z2351 u42 42),(R Z2351 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7371 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,(R Z4276 u36 36),Z757,Z757⟩,⟨(R Z1496 u94 94),Z5436,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2451,(R Z6608 u104 104),Z2451,Z2451⟩,⟨(R Z3206 u94 94),Z7536,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z909 u2 2),(R (R Z4556 u36 36) u42 42),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1657,(R Z5648 u56 56),Z1657,Z1657⟩,⟨Z2651,Z6955,Z2651,Z2651⟩,⟨Z3321,(R Z7809 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3668,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u85 Z1128 85),Z5077,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2100 121),(R Z5859 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2836,Z7142,Z2836,Z2836⟩⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5286,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z6328,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7406,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z778,Z4348,Z778,Z778⟩,⟨(R u30 Z1516 30),(R (R Z5477 u42 42) u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2516 121),Z6666,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7562,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z941 27),(R Z4616 u42 42),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,(R Z5711 u36 36),Z1813,Z1813⟩,⟨Z2684,Z7006,Z2684,Z2684⟩,⟨Z3397,Z7842,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3746,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u85 Z1175 85),Z5112,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2217 u108 108),(R Z6069 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2889,Z7165,Z2889,Z2889⟩⟩,⟨⟨(R u30 Z681 30),Z4128,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1383 91),Z5352,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2407,Z6386,Z2407,Z2407⟩,⟨Z3105,Z7458,Z3105,Z3105⟩⟩,⟨⟨Z810,Z4424,Z810,Z810⟩,⟨(R u27 Z1565 27),(R Z5557 u42 42),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,Z6895,Z2574,Z2574⟩,⟨Z3283,Z7675,Z3283,Z3283⟩⟩,⟨⟨Z1002,(R Z4677 u56 56),Z1002,Z1002⟩,⟨(R u101 Z1891 101),(R (R Z5753 u36 36) u42 42),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),Z7029,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3508,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R Z1014 u4 4),(R Z4696 u56 56),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1898 101),(R (R Z5758 u36 36) u42 42),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7034,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z406,Z3753,Z406,Z406⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u44 Z2229 44),Z6082,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2898,Z7170,Z2898,Z2898⟩⟩,⟨⟨(R u30 Z687 30),Z4148,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1389 91),(R Z5364 u42 42),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩,⟨(R u57 Z3118 57),(R Z7464 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z822,Z4444,Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z5583 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),Z6900,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3291,Z7680,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1035 68),Z4940,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1940 101),(R Z5793 u42 42),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2779 u56 56),(R Z7074 u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1207 8),(R Z5158 u42 42),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2310 101),Z6136,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2937 121),Z7315,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z733,Z4224,Z733,Z733⟩,⟨(R u91 Z1424 91),(R Z5408 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),Z6490,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u30 Z3173 30),Z7487,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1640,(R Z5618 u42 42),Z1640,Z1640⟩,⟨Z2630,Z6940,Z2630,Z2630⟩,⟨Z3307,Z7786,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u30 Z1109 30),Z5057,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1997 101),Z5841,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2804,Z7109,Z2804,Z2804⟩⟩,⟨⟨Z621,Z3854,Z621,Z621⟩,⟨(R Z1248 u72 72),Z5206,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2356,Z6286,Z2356,Z2356⟩,⟨(R u121 Z2974 121),(R Z7376 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,Z4296,Z764,Z764⟩,⟨(R u30 Z1505 30),Z5452,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,(R Z6618 u104 104),Z2464,Z2464⟩,⟨Z3211,(R Z7544 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z916,(R (R Z4576 u36 36) u56 56),Z916,Z916⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42),(R Z5670 u36 36),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6974 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3373,(R Z7814 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3692,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5870 u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2842,(R Z7148 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5309 u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2381,Z6340,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7425,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4368,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1521 30),(R Z5495 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u34 Z2547 34),Z6696,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3263,Z7655,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z971 91),Z4632,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5734 u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2689,(R Z7012 u104 104),Z2689,Z2689⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z4712 u56 56),Z1019,Z1019⟩,⟨Z1905,(R (R Z5764 u36 36) u56 56),Z1905,Z1905⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7054,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3763,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1186 85),(R Z5129 u42 42),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z6090,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨(R Z2908 u104 104),Z7295,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u30 Z691 30),Z4164,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1393 91),Z5371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R Z6462 u104 104),Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z7474,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4460,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z5591,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2593 u98 98),Z6923,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3295,Z7684,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3603,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1072 85),Z4980,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1959 37),(R Z5800 u42 42),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,Z7079,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),(R Z5163 u42 42),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2317 101),(R Z6140 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2941 121),(R Z7335 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z747,Z4244,Z747,Z747⟩,⟨(R u91 Z1428 91),Z5415,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z6578,Z2444,Z2444⟩,⟨Z3187,Z7507,Z3187,Z3187⟩⟩,⟨⟨Z896,Z4528,Z896,Z896⟩,⟨Z1650,(R Z5624 u42 42),Z1650,Z1650⟩,⟨Z2641,Z6944,Z2641,Z2641⟩,⟨Z3311,Z7795,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3645,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1113 30),Z5067,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2009 u104 104),(R Z5849 u56 56),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2824,Z7114,Z2824,Z2824⟩⟩,⟨⟨Z642,Z3862,Z642,Z642⟩,⟨(R Z1253 u72 72),Z5247,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2365,Z6304,Z2365,Z2365⟩,⟨(R u121 Z2978 121),Z7390,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4312,Z771,Z771⟩,⟨(R u30 Z1509 30),(R Z5467 u36 36),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6624 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3239,Z7554,Z3239,Z3239⟩⟩,⟨⟨Z924,(R Z4592 u42 42),Z924,Z924⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42),(R Z5677 u42 42),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42)⟩,⟨Z2677,Z6979,Z2677,Z2677⟩,⟨Z3380,Z7833,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3726,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1157,Z5094,Z1157,Z1157⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6042,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2854,Z7158,Z2854,Z2854⟩⟩,⟨⟨(R u30 Z674 30),Z4080,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1371 27),Z5321,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z6353,Z2389,Z2389⟩,⟨Z3089,Z7430,Z3089,Z3089⟩⟩,⟨⟨(R u8 Z795 8),Z4392,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1526 30),(R Z5505 u56 56),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u34 Z2557 34),Z6706,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3268,(R Z7662 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z980 91),Z4652,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R Z5739 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2693,Z7022,Z2693,Z2693⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨(R u68 Z1027 68),Z4728,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1909 37),(R Z5777 u36 36),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2760,Z7062,Z2760,Z2760⟩⟩,⟨⟨(R (R u10 Z482 10) u42 42),Z3786,(R (R u10 Z482 10) u42 42),(R (R u10 Z482 10) u42 42)⟩,⟨(R u85 Z1190 85),Z5140,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2278 37),Z6096,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2929 57),Z7302,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z712,Z4180,Z712,Z712⟩,⟨(R u27 Z1399 27),(R Z5382 u42 42),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,Z6476,Z2432,Z2432⟩,⟨(R u121 Z3144 121),Z7478,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4476 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),Z5601,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2601,Z6928,Z2601,Z2601⟩,⟨Z3299,(R Z7770 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3616,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5022 u42 42),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z5811 u42 42) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2795,Z7086,Z2795,Z2795⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨Z1231,Z5171,Z1231,Z1231⟩,⟨Z2332,Z6158,Z2332,Z2332⟩,⟨(R u121 Z2945 121),Z7342,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,Z4264,Z753,Z753⟩,⟨(R Z1473 u21 21),Z5431,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2448 44),(R Z6605 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3198,(R Z7531 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z906 u2 2),Z4544,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z1654 u94 94),Z5637,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,(R Z6951 u104 104),Z2646,Z2646⟩,⟨Z3315,(R Z7806 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z300,Z3663,Z300,Z300⟩,⟨(R u85 Z1124 85),Z5074,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2086 u33 33) u42 42),(R Z5853 u56 56),(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R Z2831 u56 56),(R Z7137 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5279 u42 42),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2372,(R Z6318 u104 104),Z2372,Z2372⟩,⟨(R u121 Z2982 121),Z7402,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,(R Z4332 u36 36),Z775,Z775⟩,⟨(R u30 Z1513 30),(R Z5472 u36 36),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6658,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3247,Z7558,Z3247,Z3247⟩⟩,⟨⟨(R Z933 u66 66),(R Z4604 u42 42),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5691,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2681,Z7003,Z2681,Z2681⟩,⟨Z3392,Z7838,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3742,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1172 u21 21),(R Z5106 u42 42),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u44 Z2175 44),Z6056,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2858,Z7162,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z678 10),Z4116,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1380 91),Z5346,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,(R Z6370 u104 104),Z2403,Z2403⟩,⟨(R Z3101 u108 108),(R Z7453 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z806,Z4412,Z806,Z806⟩,⟨(R u27 Z1559 27),(R (R Z5547 u36 36) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,Z6889,Z2563,Z2563⟩,⟨Z3276,(R Z7666 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z990,Z4668,Z990,Z990⟩,⟨(R u37 (R Z1888 u33 33) 37),(R Z5747 u56 56),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u37 Z2703 37),Z7026,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1031 68),(R Z4917 u56 56),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1913 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2775 u56 56),Z7067,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨Z1201,(R (R Z5148 u36 36) u42 42),Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z6112,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),Z7306,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4200,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u27 Z1404 27),(R Z5388 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2436 44),Z6484,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u30 Z3162 30),Z7482,(R u30 Z3162 30),(R u30 Z3162 30)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4496,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u30 Z1621 30),Z5607,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2621,Z6932,Z2621,Z2621⟩,⟨Z3303,(R Z7775 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3632,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1095,Z5036,Z1095,Z1095⟩,⟨(R u37 Z1973 37),(R Z5816 u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2800,Z7091,Z2800,Z2800⟩⟩,⟨⟨(R u68 Z596 68),Z3835,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1238,(R Z5187 u56 56),Z1238,Z1238⟩,⟨(R Z2352 u42 42),Z6166,(R Z2352 u42 42),(R Z2352 u42 42)⟩,⟨(R u57 Z2950 57),(R Z7372 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,(R Z4280 u42 42),Z758,Z758⟩,⟨(R u30 Z1501 30),Z5437,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u44 Z2452 44),(R Z6610 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3207 u94 94),(R Z7540 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z910,(R Z4560 u36 36),Z910,Z910⟩,⟨(R Z1658 u94 94),(R Z5649 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2656,Z6956,Z2656,Z2656⟩,⟨Z3326,(R Z7810 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3670,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u85 Z1131 85),(R Z5079 u42 42),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2102 121),Z5861,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,Z7143,Z2837,Z2837⟩⟩,⟨⟨Z660,Z3887,Z660,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5294 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2377,Z6330,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7407,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4352,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1517 30),(R Z5478 u42 42),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2519 121),Z6670,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7563,Z3258,Z3258⟩⟩,⟨⟨(R u27 Z945 27),(R Z4620 u42 42),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,(R Z5719 u42 42),Z1814,Z1814⟩,⟨Z2685,Z7007,Z2685,Z2685⟩,⟨Z3412,Z7846,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3747,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u85 Z1176 85),Z5115,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2219 u108 108),(R Z6070 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2890,Z7166,Z2890,Z2890⟩⟩,⟨⟨(R u10 Z682 10),Z4132,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1384 91),(R Z5354 u42 42),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2409,Z6388,Z2409,Z2409⟩,⟨(R u57 Z3106 57),Z7459,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z813,Z4428,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5569,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,Z6896,Z2578,Z2578⟩,⟨(R Z3285 u56 56),Z7676,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z1004,(R Z4680 u56 56),Z1004,Z1004⟩,⟨(R u101 Z1892 101),(R (R Z5754 u36 36) u42 42),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),Z7030,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36512 ok36512)
